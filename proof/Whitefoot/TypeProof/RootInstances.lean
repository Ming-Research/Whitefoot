module

public import Whitefoot.TypeProof.Roots
public import Whitefoot.TypeProof.FunctionChecks
public import Whitefoot.TypeProof.Placement
public import Whitefoot.TypeProof.FixedPoint

/-! # Instance readback and placement at a successful entry (#1317)

An entry's success rules out every rejection of its instance checks. The
function check of an instance asks TYPE-9 about each value its body
evaluates, binds or releases, at the instance's arguments, and the nominal
check about each field and exchange. A binding recorded by a move or by a
value initializer's delivery is asked about at the statement that records
it, typed again in the final context. The locals typing adds later are not
visible there [TYPE-6], so the two typings agree.
-/

@[expose] public section


namespace Kernel
namespace L3
namespace RootInstances

open TypingState (Returns returnsBind returnsPure returnsAfter returnsYield returnsLoop Next)
open Modules (DeclView StmtW StmtKind ExprW AtomW PlaceW CallW ArmW indexed)

variable {α β : Type}

/-! ## Reading back the checks -/

theorem accept_of_none {v : Verdict} {site} (h : v.toRejection site = none) : v = .accept := by
  cases v with
  | accept => rfl
  | reject => simp [Verdict.toRejection] at h

theorem findSomeNone {xs : List α} {f : α → Option β} (h : (xs.findSome? f).toList = []) :
    ∀ x ∈ xs, f x = none := by
  intro x mem
  cases e : xs.findSome? f with
  | some r =>
    rw [e] at h
    cases h
  | none => exact List.findSome?_eq_none_iff.mp e x mem

theorem placementClear {inv : Inventory} {qs : List LocatedQuestion} (h : placementReports inv qs = []) :
    ∀ q site, (q, site) ∈ qs → judgeType9 inv [q] = .accept :=
  fun q site mem => accept_of_none (findSomeNone h (q, site) mem)

/-- The header list reorders its inputs and keeps each question. -/
theorem mem_header {qs : List LocatedQuestion} {raw : List (Option Nat × LocatedQuestion)}
    {members : List (Nat × LocatedQuestion)} {x : LocatedQuestion}
    (h : x ∈ qs ∨ (∃ o, (o, x) ∈ raw) ∨ ∃ n, (n, x) ∈ members) : x ∈ headerQuestions qs raw members := by
  unfold headerQuestions inSourceOrder
  rcases h with h | ⟨o, h⟩ | ⟨n, h⟩
  · exact List.mem_append_right _ (List.mem_mergeSort.mpr (List.mem_append_left _ h))
  · cases o with
    | none =>
      refine List.mem_append_right _ (List.mem_mergeSort.mpr (List.mem_append_right _ ?_))
      exact List.mem_filterMap.mpr ⟨(none, x), h, rfl⟩
    | some k =>
      refine List.mem_append_left _ (List.mem_map.mpr ⟨(k, x), ?_, rfl⟩)
      refine List.mem_mergeSort.mpr (List.mem_append_right _ ?_)
      exact List.mem_filterMap.mpr ⟨(some k, x), h, rfl⟩
  · refine List.mem_append_left _ (List.mem_map.mpr ⟨(n, x), ?_, rfl⟩)
    exact List.mem_mergeSort.mpr (List.mem_append_left _ h)

/-- The checks of a successful entry, read back from its empty reports. -/
theorem rootChecks (verdicts : ModuleVerdictSources) (e : SuccessfulEntry) : RootChecks e := by
  obtain ⟨sel, u, passed⟩ := e.modules
  have decls := (verdicts e.pr e.l3 sel e.p u passed).1.1
  intro i reach
  obtain ⟨clean, nominal⟩ := e.success i reach
  obtain ⟨_, atScope⟩ := functionReadback passed.source decls e.faithful e.view e.entry reach
  refine ⟨?_, ?_⟩
  · intro sc selected
    obtain ⟨args, fns, eq⟩ := atScope sc selected
    have empty : questionsAt sc e.inv i = [] := eq.symm.trans clean
    simp only [questionsAt] at empty
    obtain ⟨consts, places⟩ := List.append_eq_nil_iff.mp empty
    exact ⟨args, fns, consts, fun q site mem => placementClear places q site mem⟩
  · intro d req
    have faults := nominal d req
    simp only [nominalFaults] at faults
    obtain ⟨consts, places⟩ := List.append_eq_nil_iff.mp faults
    have ok := placementClear places
    simp only [nominalPlacementQuestions] at ok
    refine ⟨consts, ?_, ?_, ?_⟩
    · intro pt owner q site mem
      exact ok q site (mem_header (.inr (.inl ⟨owner, List.mem_map.mpr ⟨(pt, owner, q, site), mem, rfl⟩⟩)))
    · intro gi q site mem
      exact ok q site (mem_header (.inr (.inr ⟨gi, mem⟩)))
    · intro f hf
      exact ok _ _ (mem_header (.inl (List.mem_map.mpr ⟨f, hf, rfl⟩)))

/-! ## From an accepted question to a placement -/

theorem decided {inv : Inventory} {q : PlaceQuestion} {u : Ty} (h : judgeType9 inv [q] = .accept)
    (eq : q.placed = .value u) : decidePlacement inv u q.site = true := by
  cases e : (placeSumIn inv (placeSummaries inv) u q.site).refused with
  | none => simp [decidePlacement, placeSumAt, e]
  | some w => simp [judgeType9, judgeType9In, firstReject, eq, misplacedIn, e] at h

theorem holdsAt (decides : PlacementDecides) {inv : Inventory} (decls : Declarations inv)
    {q : PlaceQuestion} {u : Ty} (h : judgeType9 inv [q] = .accept) (eq : q.placed = .value u)
    (ok : Applied inv u) : PlacementHolds inv u q.site :=
  ((decides inv decls).2 u q.site ok).mp (decided h eq)

private theorem namedAdmits {d : DeclId} {cs : List CArg} {r : TypeRow}
    (h : namedRow d cs = some r) : r.placement.admits .cellContent = true := by
  unfold namedRow at h
  split at h <;> try split at h
  all_goals cases h <;> decide

/-- Only a run's row refuses the content of a cell. -/
theorem contentAdmitted (inv : Inventory) (t : Ty) (h : ∀ p e, t ≠ .run p e) :
    (rowOf inv t).placement.admits .cellContent = true := by
  cases t with
  | run p e => exact absurd rfl (h p e)
  | named d ts cs fs =>
    simp only [rowOf]
    split
    · rename_i r hr
      exact namedAdmits hr
    · split
      · unfold classRow
        repeat' split
        all_goals first | rfl | decide
      · rfl
  | int b s =>
    unfold rowOf
    split <;> first | rfl | contradiction
  | float b =>
    unfold rowOf
    split <;> first | rfl | contradiction
  | unit => rfl
  | param k => rfl

theorem notRun {inv : Inventory} {t : Ty} (h : Concrete inv t) : ∀ p e, t ≠ .run p e := by
  rintro p e rfl
  exact h.2.2.1 p e (by rw [Ty.withArgs]; exact List.mem_cons_self)

/-- A question places the type itself, or a question places each type one
step below it at the place that step gives. -/
def Covered (inv : Inventory) (qs : List LocatedQuestion) (t : Ty) : Prop :=
  (∃ x ∈ qs, x.1.placed = .value t) ∨
  ∀ u s, (u, s) ∈ placeStepTys inv t → ∃ x ∈ qs, x.1.placed = .value u ∧ x.1.site = s

theorem Covered.mono {inv : Inventory} {qs qs' : List LocatedQuestion} {t : Ty}
    (h : Covered inv qs t) (sub : ∀ x ∈ qs, x ∈ qs') : Covered inv qs' t := by
  rcases h with ⟨x, hx, eq⟩ | parts
  · exact Or.inl ⟨x, sub x hx, eq⟩
  · refine Or.inr fun u s mem => ?_
    obtain ⟨x, hx, eq, site⟩ := parts u s mem
    exact ⟨x, sub x hx, eq, site⟩

theorem holds_of_covered (decides : PlacementDecides) {inv : Inventory} (decls : Declarations inv)
    {qs : List LocatedQuestion} (accepted : ∀ x ∈ qs, judgeType9 inv [x.1] = .accept)
    {t : Ty} (ok : ArgumentType inv [] 0 t) (run : ∀ p e, t ≠ .run p e)
    (cov : Covered inv qs t) : ∃ s, PlacementHolds inv t s := by
  rcases cov with ⟨x, hx, eq⟩ | parts
  · exact ⟨x.1.site, holdsAt decides decls (accepted x hx) eq ok.1⟩
  · refine ⟨.cellContent, ?_⟩
    intro w s' path
    cases path with
    | refl => exact contentAdmitted inv _ run
    | step _ _ u s'' _ _ mem rest =>
      obtain ⟨x, hx, eq, site⟩ := parts u s'' mem
      have pu := holdsAt decides decls (accepted x hx) eq (Scope.part decls ok mem).1
      rw [site] at pu
      exact pu w s' rest

/-! ## Typing's results do not read its state -/

def Indep (m : TM α) : Prop := ∀ s s', (m.run s).1 = (m.run s').1

theorem indepPure (x : α) : Indep (pure x : TM α) := fun _ _ => rfl

theorem indepBind {m : TM α} {f : α → TM β} (hm : Indep m) (hf : ∀ a, Indep (f a)) :
    Indep (m >>= f) := by
  intro s s'
  change ((f (m.run s).1).run (m.run s).2).1 = ((f (m.run s').1).run (m.run s').2).1
  rw [hm s s']
  exact hf _ _ _

theorem indepMap (f : α → β) {m : TM α} (h : Indep m) : Indep (f <$> m) := by
  rw [map_eq_pure_bind]
  exact indepBind h fun _ => indepPure _

theorem indepLoop (xs : List α) (b : β) {f : α → β → TM (ForInStep β)}
    (h : ∀ x y, Indep (f x y)) : Indep (forIn xs b f) := by
  induction xs generalizing b with
  | nil => rw [List.forIn_nil]; exact indepPure _
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine indepBind (h x b) fun r => ?_
    cases r with
    | done => exact indepPure _
    | yield => exact ih _

theorem indepModify (f : TState → TState) : Indep (modify f : TM PUnit) := fun _ _ => rfl

theorem indepEmit {st : Modules.Stage} {r} : Indep (emit st r) := fun _ _ => rfl

theorem indepEmitAll {st : Modules.Stage} {rs} : Indep (emitAll st rs) := fun _ _ => rfl

theorem indepNote {sc : NameScope} {owner : DeclId} {k : Modules.DeclRef → Modules.UseKind} {site} :
    Indep (note sc owner k site) := fun _ _ => rfl

theorem indepDiscard {m : TM α} (h : Indep m) : Indep (discard m) :=
  indepMap (fun _ => PUnit.unit) h

/-- Each computation's result reads only the results before it. -/
theorem returnsSelf {m : TM α} (h : Indep m) : Returns m (fun a => a = (Id.run (m.run {})).1) :=
  ⟨fun s => h s {}⟩

local syntax "indep_step" : tactic
local macro_rules
  | `(tactic| indep_step) => `(tactic| first
      | with_reducible exact indepPure _
      | with_reducible exact indepEmit
      | with_reducible exact indepEmitAll
      | with_reducible exact indepNote
      | with_reducible exact indepModify _
      | with_reducible refine indepLoop _ _ (fun _ _ => ?_)
      | with_reducible refine indepBind ?_ (fun _ => ?_)
      | with_reducible refine indepMap _ ?_
      | dsimp only
      | split)

theorem indepElab {cx : TCtx} {pt site t} : Indep (cx.elab pt site t) := by
  unfold TCtx.elab
  repeat' indep_step

set_option maxHeartbeats 1600000 in
theorem indepWalk {cx pt p w offs} : Indep (walkTy cx pt p w offs) := by
  unfold walkTy
  repeat' indep_step

theorem indepRead {cx pt p offs} : Indep (placeReadTy cx pt p offs) := by
  unfold placeReadTy
  repeat' first
    | with_reducible exact indepWalk
    | indep_step

theorem indepBorrow {cx pt p offs} : Indep (borrowTy cx pt p offs) := by
  unfold borrowTy
  repeat' first
    | with_reducible exact indepWalk
    | indep_step

mutual
theorem indepOffset {cx pt} : (a : Modules.AtomW) → Indep (offsetTy cx pt a)
  | .lit .. => by rw [offsetTy]; exact indepPure _
  | .read p => by rw [offsetTy]; exact indepBind (indepOffsets p) fun _ => indepRead
  | .move p => by rw [offsetTy]; exact indepBind (indepOffsets p) fun _ => indepRead
  | .borrow p => by rw [offsetTy]; exact indepBind (indepOffsets p) fun _ => indepBorrow

theorem indepOffsets {cx pt} : (p : Modules.PlaceW) → Indep (placeOffsets cx pt p)
  | ⟨_, steps, _⟩ => by rw [placeOffsets]; exact indepSteps steps

theorem indepSteps {cx pt} : (steps : List Modules.PStep) → Indep (stepsOffsets cx pt steps)
  | [] => by rw [stepsOffsets]; exact indepPure _
  | st :: rest => by
    rw [stepsOffsets]
    exact indepBind (indepStep st) fun _ => indepBind (indepSteps rest) fun _ => indepPure _

theorem indepStep {cx pt} : (st : Modules.PStep) → Indep (stepOffsets cx pt st)
  | .index i => by rw [stepOffsets]; exact indepBind (indepOffset i) fun _ => indepPure _
  | .range lo hi => by
    rw [stepOffsets]
    exact indepBind (indepOffset lo) fun _ => indepBind (indepOffset hi) fun _ => indepPure _
  | .field _ => by rw [stepOffsets]; exact indepPure _
  | .payload _ _ => by rw [stepOffsets]; exact indepPure _
  | .referent => by rw [stepOffsets]; exact indepPure _
end

theorem indepPlace {cx pt p w} : Indep (placeTy cx pt p w) := by
  unfold placeTy
  exact indepBind (indepOffsets p) fun _ => indepWalk

set_option maxHeartbeats 800000 in
theorem indepAtom {cx pt a} : Indep (atomTy cx pt a) := by
  cases a <;> rw [atomTy]
  all_goals repeat' first
    | with_reducible exact indepOffset _
    | with_reducible exact indepElab
    | indep_step

theorem indepExpect {site m n} : Indep (expect site m n) := by
  unfold expect
  repeat' indep_step

set_option maxHeartbeats 800000 in
theorem indepResolve {cx pt c} : Indep (resolveCallee cx pt c) := by
  unfold resolveCallee
  repeat' indep_step

theorem indepArgs {cx pt ps row args} : Indep (checkArgs cx pt ps row args) := by
  unfold checkArgs
  repeat' first
    | with_reducible exact indepAtom
    | with_reducible exact indepExpect
    | with_reducible exact indepPlace
    | indep_step

theorem indepOperands {cx pt args} : Indep (checkOperands cx pt args) := by
  unfold checkOperands
  repeat' first | with_reducible exact indepAtom | indep_step

private theorem indepConstructed {cx pt c id v} : Indep (constructedTy cx pt c id v) := by
  unfold constructedTy
  repeat' first
    | with_reducible exact indepOperands
    | with_reducible exact indepArgs
    | indep_step

theorem indepConstruction {cx pt c id v} : Indep (constructionTy cx pt c id v) := by
  unfold constructionTy
  repeat' first
    | with_reducible exact indepConstructed
    | with_reducible exact indepOperands
    | indep_step

theorem indepMember {cx pt c r iface name} : Indep (memberCall cx pt c r iface name) := by
  unfold memberCall
  repeat' indep_step

set_option maxHeartbeats 800000 in
theorem indepInferred {cx pt c n} : Indep (Prelude.inferredArgs cx pt c n) := by
  unfold Prelude.inferredArgs
  repeat' first
    | with_reducible exact indepAtom
    | with_reducible exact indepOperands
    | indep_step

theorem indepCallArgs {cx pt c n ps} : Indep (Prelude.callArgs cx pt c n ps) := by
  unfold Prelude.callArgs Prelude.writtenArgs
  repeat' first
    | with_reducible exact indepInferred
    | with_reducible exact indepOperands
    | indep_step

set_option maxHeartbeats 1000000 in
theorem indepCall {cx pt c} : Indep (callTy cx pt c) := by
  unfold callTy
  repeat' first
    | with_reducible exact indepResolve
    | with_reducible exact indepConstruction
    | with_reducible exact indepCallArgs
    | with_reducible exact indepMember
    | with_reducible exact indepOperands
    | with_reducible exact indepArgs
    | indep_step

theorem indepExpr {cx pt e} : Indep (exprTy cx pt e) := by
  cases e <;> rw [exprTy]
  all_goals repeat' first
    | with_reducible exact indepAtom
    | with_reducible exact indepCall
    | indep_step

/-! ## Typing reads a local only through a lookup at its point -/

abbrev Locals := List ((String × Point × ScopeKey) × LocalTy)
abbrev Pending := List (List Nat × String × Point × List Nat)

def withLocals (cx : TCtx) (L : Locals) : TCtx := { cx with locals := L }

section
variable {cx : TCtx} {L : Locals}

theorem wSc : (withLocals cx L).sc = cx.sc := rfl
theorem wInv : (withLocals cx L).inv = cx.inv := rfl
theorem wBounds : (withLocals cx L).bounds = cx.bounds := rfl
theorem wLocal (l : LocalDecl) : (withLocals cx L).localTy l = L.lookup (l.name, l.point, l.scope) := rfl

end

/-- Two lists of locals agree on every local a place base looks up at `pt`. -/
def SameAt (sc : NameScope) (L L' : Locals) (pt : Point) : Prop :=
  ∀ p l, lookup sc (placeBaseUse p pt) = .ok (.local l) →
    L.lookup (l.name, l.point, l.scope) = L'.lookup (l.name, l.point, l.scope)

private theorem boolBranch {γ : Type} (b : Bool) (x y : γ) :
    (if b then x else y) = (match b with | true => x | false => y) := by
  cases b <;> rfl

section
variable {cx : TCtx} {L : Locals}

theorem elabEq (pt site t) : (withLocals cx L).elab pt site t = cx.elab pt site t := by
  simp only [TCtx.elab, wSc]

theorem resolveEq (pt c) : resolveCallee (withLocals cx L) pt c = resolveCallee cx pt c := by
  simp only [resolveCallee, wSc, ↓boolBranch]

theorem memberEq (pt c r iface name) :
    memberCall (withLocals cx L) pt c r iface name = memberCall cx pt c r iface name := by
  simp only [memberCall, wSc]

theorem formalEq (g) : formalSig (withLocals cx L) g = formalSig cx g := by
  simp only [formalSig, wSc]

theorem sourceSigEq (m f d σ ρ φ) : sourceSig (withLocals cx L) m f d σ ρ φ = sourceSig cx m f d σ ρ φ := by
  simp only [sourceSig, wSc]

theorem boundFaultsEq (site ps xs) : boundFaults (withLocals cx L) site ps xs = boundFaults cx site ps xs := by
  simp only [boundFaults, wInv, wBounds, ↓boolBranch]

theorem writtenBoundsEq (pt site ps items) :
    writtenBoundFaults (withLocals cx L) pt site ps items = writtenBoundFaults cx pt site ps items := by
  simp only [writtenBoundFaults, wSc, boundFaultsEq]

end

section
variable {cx : TCtx} {L L' : Locals} {pt : Point} (same : SameAt cx.sc L L' pt)
include same

theorem baseEq {p : PlaceW} {found : Found} (get : lookup cx.sc (placeBaseUse p pt) = .ok found) :
    foundTy (withLocals cx L) found = foundTy (withLocals cx L') found := by
  cases found with
  | «local» l => simp only [foundTy, wSc, wLocal, same p l get]
  | target t c =>
    cases t with
    | decl r d => cases r <;> cases c <;> rfl
    | _ => cases c <;> rfl

theorem walkEq (p : PlaceW) (w : PlaceUse) (offs : List (List (Option MT))) :
    walkTy (withLocals cx L) pt p w offs = walkTy (withLocals cx L') pt p w offs := by
  simp only [walkTy, wSc, wInv, ↓boolBranch]
  cases get : lookup cx.sc (placeBaseUse p pt) with
  | error => rfl
  | ok found => simp only [baseEq same get]

theorem readEq (p : PlaceW) (offs : List (List (Option MT))) :
    placeReadTy (withLocals cx L) pt p offs = placeReadTy (withLocals cx L') pt p offs := by
  simp only [placeReadTy, walkEq same]

theorem borrowEq (p : PlaceW) (offs : List (List (Option MT))) :
    borrowTy (withLocals cx L) pt p offs = borrowTy (withLocals cx L') pt p offs := by
  simp only [borrowTy, walkEq same, wInv]

omit same in
mutual
theorem offsetEq (same : SameAt cx.sc L L' pt) :
    (a : Modules.AtomW) → offsetTy (withLocals cx L) pt a = offsetTy (withLocals cx L') pt a
  | .lit .. => by simp only [offsetTy, wSc]
  | .read p => by simp only [offsetTy, offsetsEq same p, readEq same]
  | .move p => by simp only [offsetTy, offsetsEq same p, readEq same]
  | .borrow p => by simp only [offsetTy, offsetsEq same p, borrowEq same]

theorem offsetsEq (same : SameAt cx.sc L L' pt) :
    (p : Modules.PlaceW) → placeOffsets (withLocals cx L) pt p = placeOffsets (withLocals cx L') pt p
  | ⟨_, steps, _⟩ => by simp only [placeOffsets, stepsEq same steps]

theorem stepsEq (same : SameAt cx.sc L L' pt) :
    (steps : List Modules.PStep) → stepsOffsets (withLocals cx L) pt steps = stepsOffsets (withLocals cx L') pt steps
  | [] => by simp only [stepsOffsets]
  | st :: rest => by simp only [stepsOffsets, stepEq same st, stepsEq same rest]

theorem stepEq (same : SameAt cx.sc L L' pt) :
    (st : Modules.PStep) → stepOffsets (withLocals cx L) pt st = stepOffsets (withLocals cx L') pt st
  | .index i => by simp only [stepOffsets, offsetEq same i]
  | .range lo hi => by simp only [stepOffsets, offsetEq same lo, offsetEq same hi]
  | .field _ => by simp only [stepOffsets]
  | .payload _ _ => by simp only [stepOffsets]
  | .referent => by simp only [stepOffsets]
end

theorem placeEq (p : PlaceW) (w : PlaceUse) :
    placeTy (withLocals cx L) pt p w = placeTy (withLocals cx L') pt p w := by
  simp only [placeTy, offsetsEq same, walkEq same]

theorem atomEq (a : AtomW) : atomTy (withLocals cx L) pt a = atomTy (withLocals cx L') pt a := by
  cases a <;> simp only [atomTy, elabEq, wBounds, offsetEq same, ↓boolBranch]

theorem checkArgsEq (params row args) :
    checkArgs (withLocals cx L) pt params row args = checkArgs (withLocals cx L') pt params row args := by
  simp only [checkArgs, atomEq same, placeEq same]

theorem checkOperandsEq (args) :
    checkOperands (withLocals cx L) pt args = checkOperands (withLocals cx L') pt args := by
  simp only [checkOperands, atomEq same]

theorem operandsEq (c : CallW) :
    operandTypes (withLocals cx L) pt c = operandTypes (withLocals cx L') pt c := by
  simp only [operandTypes, atomEq same]

theorem constructEq (c id v) :
    constructionTy (withLocals cx L) pt c id v = constructionTy (withLocals cx L') pt c id v := by
  simp only [constructionTy, constructedTy, wInv, wSc, checkOperandsEq same, checkArgsEq same, ↓boolBranch]

theorem inferredEq (c : CallW) (n : String) :
    Prelude.inferredArgs (withLocals cx L) pt c n = Prelude.inferredArgs (withLocals cx L') pt c n := by
  simp only [Prelude.inferredArgs, atomEq same, checkOperandsEq same]

theorem callArgsEq (c : CallW) (n : String) (ps : List XParam) :
    Prelude.callArgs (withLocals cx L) pt c n ps = Prelude.callArgs (withLocals cx L') pt c n ps := by
  simp only [Prelude.callArgs, Prelude.writtenArgs, inferredEq same, boundFaultsEq, wSc, writtenBoundsEq,
    checkOperandsEq same]

theorem callEq (c : CallW) : callTy (withLocals cx L) pt c = callTy (withLocals cx L') pt c := by
  simp only [callTy, resolveEq, constructEq same, callArgsEq same, wSc, wInv, wBounds, memberEq, checkArgsEq same,
    formalEq, writtenBoundsEq, sourceSigEq, checkOperandsEq same, operandsEq same] <;> rfl

theorem exprEq (e : ExprW) : exprTy (withLocals cx L) pt e = exprTy (withLocals cx L') pt e := by
  cases e <;> simp only [exprTy, atomEq same, wInv, wBounds, callEq same]

end

/-! ## Where a looked-up local is visible -/

theorem candidateLocal {sc : NameScope} {u : NameUse} {l : LocalDecl}
    (h : Found.local l ∈ sc.candidates u) : l ∈ sc.locals ∧ l.region.covers sc.d.stmts u.point = true := by
  unfold NameScope.candidates at h
  split at h
  · exact nomatch h
  · obtain ⟨part, _⟩ := List.mem_filter.mp h
    rcases List.mem_append.mp part with loc | global
    · obtain ⟨a, ha, eq⟩ := List.mem_map.mp loc
      cases eq
      obtain ⟨hl, ok⟩ := List.mem_filter.mp ha
      simp only [Bool.and_eq_true] at ok
      exact ⟨hl, ok.2⟩
    · unfold moduleCandidates at global
      have mem := (PartTypes.candidate_mem _ _ [] global).resolve_left (by simp)
      split at mem <;> simp at mem

/-- A lookup outside the label domain that finds a local finds one of the
declaration's locals whose region covers the use's point. -/
theorem lookupLocal {sc : NameScope} {u : NameUse} {l : LocalDecl} (domain : u.domain ≠ .label)
    (get : lookup sc u = .ok (.local l)) : l ∈ sc.locals ∧ l.region.covers sc.d.stmts u.point = true := by
  cases e : u.path.single? with
  | none =>
    unfold lookup at get
    simp only [e] at get
    split at get <;> cases get
    rename_i eq
    have h : Found.local l ∈ [Found.local l] := List.mem_cons_self
    rw [← eq] at h
    obtain ⟨_, _, m⟩ := List.mem_flatMap.mp h
    obtain ⟨_, _, absurd⟩ := List.mem_map.mp m
    cases absurd
  | some n =>
    have ne : (u.domain == NameDomain.label) = false := by simpa using domain
    unfold lookup at get
    simp only [e, ne, Bool.false_eq_true, ↓reduceIte] at get
    split at get
    · rename_i x eq
      cases get
      have h : Found.local l ∈ sc.candidates u := by
        rw [eq]
        exact List.mem_cons_self
      exact candidateLocal h
    · split at get <;> cases get

/-- A local with a statement point is a body binder of that statement. A
binder of a value initializer starts after its statement. -/
def BodyRegion (stmts : List StmtW) (l : LocalDecl) : Prop :=
  ∀ i, l.point = some i → ∃ s, stmts[i]? = some s ∧
    ((∃ b, l.region = .afterStmt i b) ∨
     (∃ b, l.region = .inBlock i b) ∧ ∀ x inner, s.kind ≠ .letValue x inner)

set_option maxHeartbeats 1600000 in
theorem bodyRegion {d : DeclView} {l : LocalDecl} (mem : l ∈ localsOf d) : BodyRegion d.stmts l := by
  unfold localsOf at mem
  obtain ⟨ln, hln, rfl⟩ := List.mem_map.mp mem
  unfold Modules.DeclView.localDecls at hln
  simp only [List.mem_append] at hln
  rcases hln with ((((gens | sigs) | params) | results) | defs) | body
  · obtain ⟨g, _, h⟩ := List.mem_flatMap.mp gens
    intro i pt
    split at h
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
      cases pt
    · split at h
      · obtain rfl := List.mem_singleton.mp h
        cases pt
      · split at h <;> (obtain rfl := List.mem_singleton.mp h) <;> cases pt
  · obtain ⟨⟨_, g⟩, _, h⟩ := List.mem_flatMap.mp sigs
    intro i pt
    dsimp only at h
    split at h
    · rcases List.mem_append.mp h with h | h <;> obtain ⟨_, _, rfl⟩ := List.mem_map.mp h <;> cases pt
    · cases h
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp params
    intro i pt
    cases pt
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp results
    intro i pt
    cases pt
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp defs
    intro i pt
    cases pt
  · obtain ⟨⟨j, s⟩, hjs, h⟩ := List.mem_flatMap.mp body
    have get : d.stmts[j]? = some s := (indexed_iff (xs := d.stmts)).mp hjs
    dsimp only at h
    cases k : s.kind <;> rw [k] at h
    all_goals repeat' first
      | (simp at h; done)
      | contradiction
      | (obtain ⟨_, _, rfl⟩ := List.mem_map.mp h)
      | (obtain ⟨_, _, h⟩ := List.mem_flatMap.mp h)
      | (rcases List.mem_cons.mp h with rfl | h)
      | split at h
    all_goals (intro i pt; obtain rfl : j = i := Option.some.inj pt)
    all_goals first
      | exact ⟨s, get, .inl ⟨_, rfl⟩⟩
      | exact ⟨s, get, .inr ⟨⟨_, rfl⟩, fun x inner h' => by rw [k] at h'; cases h'⟩⟩

/-- A key typing adds at statement `k` or later: its point is `k` or later,
or it is a value initializer's binder whose block holds a statement from
`k` on. -/
def Late (stmts : List StmtW) (k : Nat) (key : String × Point × ScopeKey) : Prop :=
  (∃ j, key.2.1 = some j ∧ k ≤ j) ∨
  ∃ i s x inner, stmts[i]? = some s ∧ s.kind = .letValue x inner ∧ key = (x, some i, .block s.scope) ∧
    ∃ j g, k ≤ j ∧ stmts[j]? = some g ∧ (s.scope ++ [inner]).isPrefixOf g.scope = true

theorem Late.earlier {stmts : List StmtW} {k n : Nat} {key : String × Point × ScopeKey}
    (h : Late stmts k key) (le : n ≤ k) : Late stmts n key := by
  rcases h with ⟨j, pt, lk⟩ | ⟨i, s, x, inner, get, kind, eq, j, g, lj, getg, pre⟩
  · exact Or.inl ⟨j, pt, Nat.le_trans le lk⟩
  · exact Or.inr ⟨i, s, x, inner, get, kind, eq, j, g, Nat.le_trans le lj, getg, pre⟩

theorem coversAt {stmts : List StmtW} {r : Region} {i k : Nat} (h : r.coversStmt stmts k = true)
    (shape : (∃ b, r = .afterStmt i b) ∨ ∃ b, r = .inBlock i b) : i < k := by
  rcases shape with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · simp only [Region.coversStmt, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1
  · simp only [Region.coversStmt, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1

theorem afterInitializer {stmts : List StmtW} {i k : Nat} {b : List Nat} {s g : StmtW} {x : String}
    {inner j : Nat} (h : (Region.afterStmt i b).coversStmt stmts k = true) (get : stmts[i]? = some s)
    (kind : s.kind = .letValue x inner) (le : k ≤ j) (getg : stmts[j]? = some g) :
    (s.scope ++ [inner]).isPrefixOf g.scope = false := by
  simp only [Region.coversStmt, Region.initializerBlock, get, kind, Option.all, Bool.and_eq_true,
    List.all_eq_true] at h
  have mem : g ∈ stmts.drop k := List.mem_of_getElem?
    (show (stmts.drop k)[j - k]? = some g by
      rw [List.getElem?_drop, show k + (j - k) = j by omega]
      exact getg)
  simpa using h.2 g mem

/-- A local visible at statement `k` has no key typing adds from `k` on. -/
theorem notLate {d : DeclView} {l : LocalDecl} (mem : l ∈ localsOf d) {k : Nat}
    (covers : l.region.coversStmt d.stmts k = true) : ¬ Late d.stmts k (l.name, l.point, l.scope) := by
  have region := bodyRegion mem
  rintro (⟨j, pt, le⟩ | ⟨i, s, x, inner, get, kind, key, j, g, le, getg, pre⟩)
  · obtain ⟨_, _, shape⟩ := region j pt
    have lt := coversAt covers (shape.imp id fun h => h.1)
    omega
  · have pt : l.point = some i := (Prod.mk.inj (Prod.mk.inj key).2).1
    obtain ⟨s', get', shape⟩ := region i pt
    rw [get] at get'
    cases get'
    rcases shape with ⟨b, eq⟩ | ⟨_, notValue⟩
    · rw [eq] at covers
      have free := afterInitializer covers get kind le getg
      rw [free] at pre
      cases pre
    · exact notValue x inner kind

theorem lookupAppend (L new : Locals) (key : String × Point × ScopeKey) :
    (L ++ new).lookup key = (L.lookup key).or (new.lookup key) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    obtain ⟨k', v⟩ := a
    rw [List.cons_append, List.lookup_cons, List.lookup_cons]
    cases key == k' with
    | true => rfl
    | false => exact ih

theorem lookupNone {xs : Locals} {k : String × Point × ScopeKey} (h : k ∉ xs.map Prod.fst) :
    xs.lookup k = none := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨key, val⟩ := a
    rw [List.lookup_cons]
    by_cases same : k = key
    · subst same
      exact (h (by simp)).elim
    · have ne : (k == key) = false := by simp [same]
      rw [ne]
      exact ih fun m => h (List.mem_cons_of_mem _ m)

/-- Appending keys added from statement `k` on keeps every lookup at `k`. -/
theorem sameAt_append {sc : NameScope} {L new : Locals} {k : Nat} (ls : sc.locals = localsOf sc.d)
    (late : ∀ key ∈ new.map Prod.fst, Late sc.d.stmts k key) : SameAt sc L (L ++ new) (some k) := by
  intro p l get
  obtain ⟨mem, covers⟩ := lookupLocal (by simp [placeBaseUse]) get
  rw [ls] at mem
  have absent : (l.name, l.point, l.scope) ∉ new.map Prod.fst :=
    fun m => notLate mem covers (late _ m)
  rw [lookupAppend, lookupNone absent]
  cases L.lookup (l.name, l.point, l.scope) <;> rfl

/-! ## The statement walk records what the final context asks again -/

/-- Every key of a list was added at statement `i`. -/
abbrev Points (i : Nat) (ls : Locals) : Prop := ∀ x ∈ ls, x.1.2.1 = some i

theorem Points.nil {i : Nat} : Points i [] := fun _ h => nomatch h

theorem Points.one {i : Nat} {x : String} {sk : ScopeKey} {v : LocalTy} : Points i [((x, some i, sk), v)] :=
  fun y hy => by
    obtain rfl := List.mem_singleton.mp hy
    rfl

theorem Points.append {i : Nat} {a b : Locals} (ha : Points i a) (hb : Points i b) : Points i (a ++ b) :=
  fun y hy => (List.mem_append.mp hy).elim (ha y) (hb y)

theorem Points.late {stmts : List StmtW} {k : Nat} {new : Locals} (h : Points k new) :
    ∀ key ∈ new.map Prod.fst, Late stmts k key := by
  intro key m
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp m
  exact Or.inl ⟨k, h y hy, Nat.le_refl k⟩

set_option maxHeartbeats 500000 in
theorem destrPoints {cx i scope site q bs rest src} :
    Returns (destrTy cx i scope site q bs rest src) (Points i) := by
  unfold destrTy
  repeat' first
    | with_reducible refine returnsAfter (fun _ => ?_)
    | with_reducible refine returnsPure ?_
    | exact Points.nil
    | dsimp only
    | split
  intro x hx
  obtain ⟨⟨fld, b⟩, _, sel⟩ := List.mem_filterMap.mp hx
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp sel
  rfl

private theorem returnsIf {c : Prop} [Decidable c] {yes no : TM α} {P : α → Prop}
    (left : Returns yes P) (right : Returns no P) : Returns (if c then yes else no) P := by
  split <;> assumption

theorem atomicPoints {cx i scope hs} : Returns (atomicTy cx i scope hs) (Points i) := by
  induction hs with
  | nil => rw [atomicTy]; exact returnsPure Points.nil
  | cons h hs ih =>
    rw [atomicTy]
    refine returnsAfter fun _ => returnsBind ih fun rest hp => ?_
    split
    · exact returnsPure (Points.append Points.one hp)
    · exact returnsPure hp

set_option maxHeartbeats 1100000 in
theorem matchPoints {cx : TCtx} {i : Nat} {scope : List Nat} {e : ExprW} {arms : List ArmW} :
    Returns (matchTy cx i scope e arms) (Points i) := by
  unfold matchTy
  try simp only [bind_pure]
  refine returnsAfter fun out => ?_
  split
  · rename_i t through _
    try dsimp only
    refine returnsIf (returnsAfter fun _ => ?_) ?_
    all_goals
      refine returnsLoop (P := Points i) Points.nil ?_
      intro a _ prior ok
      try dsimp only
      cases a.head with
      | variant name binds site =>
        try dsimp only
        generalize enumOf cx.inv t = enumDecl
        split
        · split
          · exact returnsAfter fun _ => returnsPure ok
          · refine returnsAfter fun _ => returnsYield (returnsLoop ok ?_)
            rintro ⟨fld, b⟩ _ acc valid
            try dsimp only
            split
            · exact returnsPure (valid.append Points.one)
            · exact returnsAfter fun _ => returnsPure valid
        · exact returnsPure ok
      | _ =>
        repeat' first
          | with_reducible refine returnsAfter (fun _ => ?_)
          | with_reducible refine returnsPure ?_
          | exact ok
          | dsimp only
          | split
  · exact returnsAfter fun _ => returnsPure Points.nil

/-- What statement `i` records of the local it binds, read in the locals
`ls` before statement `k`: a moved binding its move, a value initializer's
binding the delivery that fills it. No delivery binds a local of its own. -/
def Recorded (cx0 : TCtx) (k : Nat) (ls : Locals) (i : Nat) (lt : LocalTy) : Prop :=
  i < k ∧ ∃ s, cx0.sc.d.stmts[i]? = some s ∧
    (∀ x q, s.kind = .letE x (.atom (.move q)) → ∀ w, lt.mt = .owned w →
      (Id.run ((atomTy (withLocals cx0 ls) (some i) (.move q)).run {})).1 = some (.owned w)) ∧
    (∀ x inner, s.kind = .letValue x inner → ∀ w, lt.mt = .owned w → ∃ j g e, i < j ∧ j < k ∧
      cx0.sc.d.stmts[j]? = some g ∧ g.kind = .give e ∧ (s.scope ++ [inner]).isPrefixOf g.scope = true ∧
      (Id.run ((exprTy (withLocals cx0 ls) (some j) e).run {})).1 = some (.owned w)) ∧
    (∀ e, s.kind ≠ .give e)

/-- A pending value initializer, met before statement `k`. -/
def Waiting (stmts : List StmtW) (k : Nat) (q : List Nat × String × Point × List Nat) : Prop :=
  ∃ i s x inner, i < k ∧ stmts[i]? = some s ∧ s.kind = .letValue x inner ∧
    q = (s.scope ++ [inner], x, some i, s.scope)

structure Good (cx0 : TCtx) (k : Nat) (L : Locals) (pending : Pending) : Prop where
  header : ∀ x ∈ L, x.1.2.1 = none → x ∈ cx0.locals
  body : ∀ x ∈ L, ∀ i, x.1.2.1 = some i → Recorded cx0 k L i x.2
  waiting : ∀ q ∈ pending, Waiting cx0.sc.d.stmts k q

abbrev AtStmt (cx0 : TCtx) (k : Nat) (acc : TCtx × Pending) : Prop :=
  ∃ L, acc.1 = withLocals cx0 L ∧ Good cx0 k L acc.2

theorem lateKey {stmts : List StmtW} {k i0 : Nat} {s0 g : StmtW} {x : String} {inner : Nat} {v : LocalTy}
    (get0 : stmts[i0]? = some s0) (kind0 : s0.kind = .letValue x inner) (get : stmts[k]? = some g)
    (pre : (s0.scope ++ [inner]).isPrefixOf g.scope = true) :
    ∀ key ∈ [((x, some i0, ScopeKey.block s0.scope), v)].map Prod.fst, Late stmts k key := by
  intro key m
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp m
  obtain rfl := List.mem_singleton.mp hy
  exact Or.inr ⟨i0, s0, x, inner, get0, kind0, rfl, k, g, Nat.le_refl k, get, pre⟩

theorem lastMem {xs : List α} {a : α} (h : xs.getLast? = some a) : a ∈ xs := by
  obtain ⟨_, last⟩ := List.getLast?_eq_some_iff.mp h
  rw [last]
  simp

section
variable {cx0 : TCtx} {k : Nat} {L : Locals} {p : Pending}

theorem Recorded.next {i : Nat} {lt : LocalTy} (h : Recorded cx0 k L i lt) : Recorded cx0 (k + 1) L i lt := by
  obtain ⟨ik, s, get, move, value, give⟩ := h
  refine ⟨Nat.lt_succ_of_lt ik, s, get, move, ?_, give⟩
  intro x inner kind w eq
  obtain ⟨j, g, e, ij, jk, getg, kindg, pre, ty⟩ := value x inner kind w eq
  exact ⟨j, g, e, ij, Nat.lt_succ_of_lt jk, getg, kindg, pre, ty⟩

theorem Waiting.next {stmts : List StmtW} {q} (h : Waiting stmts k q) : Waiting stmts (k + 1) q := by
  obtain ⟨i, s, x, inner, lt, get, kind, eq⟩ := h
  exact ⟨i, s, x, inner, Nat.lt_succ_of_lt lt, get, kind, eq⟩

theorem Recorded.extend {new : Locals} {i : Nat} {lt : LocalTy} (h : Recorded cx0 k L i lt)
    (ls : cx0.sc.locals = localsOf cx0.sc.d)
    (late : ∀ key ∈ new.map Prod.fst, Late cx0.sc.d.stmts k key) : Recorded cx0 (k + 1) (L ++ new) i lt := by
  obtain ⟨ik, s, get, move, value, give⟩ := h
  refine ⟨Nat.lt_succ_of_lt ik, s, get, ?_, ?_, give⟩
  · intro x q kind w eq
    rw [← atomEq (cx := cx0) (sameAt_append (L := L) ls fun key m => (late key m).earlier (Nat.le_of_lt ik))]
    exact move x q kind w eq
  · intro x inner kind w eq
    obtain ⟨j, g, e, ij, jk, getg, kindg, pre, ty⟩ := value x inner kind w eq
    refine ⟨j, g, e, ij, Nat.lt_succ_of_lt jk, getg, kindg, pre, ?_⟩
    rw [← exprEq (cx := cx0) (sameAt_append (L := L) ls fun key m => (late key m).earlier (Nat.le_of_lt jk))]
    exact ty

theorem Good.keep (h : Good cx0 k L p) : Good cx0 (k + 1) L p :=
  ⟨h.header, fun x hx i pt => (h.body x hx i pt).next, fun q hq => (h.waiting q hq).next⟩

theorem Good.wait (h : Good cx0 k L p) {q} (w : Waiting cx0.sc.d.stmts (k + 1) q) :
    Good cx0 (k + 1) L (p ++ [q]) := by
  refine ⟨h.header, fun x hx i pt => (h.body x hx i pt).next, ?_⟩
  intro q' hq
  rcases List.mem_append.mp hq with old | added
  · exact (h.waiting q' old).next
  · rw [List.mem_singleton.mp added]
    exact w

theorem Good.extend {new : Locals} (h : Good cx0 k L p) (ls : cx0.sc.locals = localsOf cx0.sc.d)
    (late : ∀ key ∈ new.map Prod.fst, Late cx0.sc.d.stmts k key)
    (points : ∀ x ∈ new, x.1.2.1 ≠ none)
    (recorded : ∀ x ∈ new, ∀ i, x.1.2.1 = some i → Recorded cx0 (k + 1) (L ++ new) i x.2) :
    Good cx0 (k + 1) (L ++ new) p := by
  refine ⟨?_, ?_, fun q hq => (h.waiting q hq).next⟩
  · intro x hx pt
    rcases List.mem_append.mp hx with old | added
    · exact h.header x old pt
    · exact absurd pt (points x added)
  · intro x hx i pt
    rcases List.mem_append.mp hx with old | added
    · exact (h.body x old i pt).extend ls late
    · exact recorded x added i pt

/-- Statement `k` adds keys at its own point. A move it records reads only
the locals before it. -/
theorem Good.current {new : Locals} {s : StmtW} (h : Good cx0 k L p) (ls : cx0.sc.locals = localsOf cx0.sc.d)
    (get : cx0.sc.d.stmts[k]? = some s) (points : Points k new)
    (move : ∀ x q, s.kind = .letE x (.atom (.move q)) → ∀ y ∈ new, ∀ w, y.2.mt = .owned w →
      (Id.run ((atomTy (withLocals cx0 L) (some k) (.move q)).run {})).1 = some (.owned w))
    (value : ∀ x inner, s.kind ≠ .letValue x inner) (give : ∀ e, s.kind ≠ .give e) :
    Good cx0 (k + 1) (L ++ new) p := by
  refine h.extend ls (Points.late points) ?_ ?_
  · intro y hy eq
    rw [points y hy] at eq
    cases eq
  · intro y hy i pt
    have ik : i = k := (Option.some.inj ((points y hy).symm.trans pt)).symm
    rw [ik]
    refine ⟨Nat.lt_succ_self k, s, get, fun x q kind w eq => ?_, fun x inner kind => absurd kind (value x inner),
      give⟩
    rw [← atomEq (cx := cx0) (sameAt_append (L := L) ls (Points.late points))]
    exact move x q kind y hy w eq

/-- A delivery fills the binding of the pending initializer its selection
names, which no statement before it has filled. -/
theorem Good.deliver {g : StmtW} {e : ExprW} (h : Good cx0 k L p) (ls : cx0.sc.locals = localsOf cx0.sc.d)
    (get : cx0.sc.d.stmts[k]? = some g) (kind : g.kind = .give e)
    {path : List Nat} {x : String} {xpt : Point} {xsc : List Nat}
    (sel : (p.filter fun a => a.1.isPrefixOf g.scope).getLast? = some (path, x, xpt, xsc))
    {mt : MT} (hm : some mt = (Id.run ((exprTy (withLocals cx0 L) (some k) e).run {})).1) :
    Good cx0 (k + 1) (L ++ [((x, xpt, .block xsc), ({ mt := mt } : LocalTy))]) p := by
  obtain ⟨inP, pre⟩ := List.mem_filter.mp (lastMem sel)
  obtain ⟨i0, s0, x0, inner, lt0, get0, kind0, eq⟩ := h.waiting _ inP
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
  have late := lateKey (v := ({ mt := mt } : LocalTy)) get0 kind0 get pre
  refine h.extend ls late ?_ ?_
  · intro y hy
    obtain rfl := List.mem_singleton.mp hy
    simp
  · intro y hy i' pt
    obtain rfl := List.mem_singleton.mp hy
    have e' : i' = i0 := (Option.some.inj pt).symm
    rw [e']
    refine ⟨Nat.lt_succ_of_lt lt0, s0, get0, (fun _ _ k' => by rw [kind0] at k'; cases k'), ?_,
      (fun _ k' => by rw [kind0] at k'; cases k')⟩
    intro x' inner' k' w eqw
    rw [kind0] at k'
    injection k' with _ hinner
    have eq' : mt = .owned w := eqw
    subst eq'
    refine ⟨k, g, e, lt0, Nat.lt_succ_self k, get, kind, by rw [← hinner]; exact pre, ?_⟩
    rw [← exprEq (cx := cx0) (sameAt_append (L := L) ls late)]
    exact hm.symm

end

theorem scan {xs : List StmtW} {P : Nat → TCtx × Pending → Prop} {start : TCtx × Pending} {n : Nat}
    {f : Nat × StmtW → TCtx × Pending → TM (ForInStep (TCtx × Pending))}
    (h : P n start)
    (step : ∀ i s, (i, s) ∈ (List.range' n xs.length).zip xs →
      ∀ acc, P i acc → Returns (f (i, s) acc) (Next (P (i + 1)))) :
    Returns (forIn ((List.range' n xs.length).zip xs) start f) (P (n + xs.length)) := by
  induction xs generalizing n start with
  | nil =>
    change Returns (forIn ([] : List (Nat × StmtW)) start f) (P n)
    rw [List.forIn_nil]
    exact returnsPure h
  | cons s xs ih =>
    rw [List.length_cons, List.range'_succ, List.zip_cons_cons] at step ⊢
    rw [List.forIn_cons, show n + (xs.length + 1) = n + 1 + xs.length by omega]
    refine returnsBind (step n s List.mem_cons_self start h) fun r hr => ?_
    cases r with
    | done => exact False.elim hr
    | yield mid =>
      apply ih (start := mid) (n := n + 1) hr
      exact fun i t mem => step i t (List.mem_cons_of_mem _ mem)

theorem walk {cx0 : TCtx} {f : Nat × StmtW → TCtx × Pending → TM (ForInStep (TCtx × Pending))}
    (start : AtStmt cx0 0 (cx0, []))
    (step : ∀ i s, (i, s) ∈ indexed cx0.sc.d.stmts → ∀ L p, Good cx0 i L p →
      Returns (f (i, s) (withLocals cx0 L, p)) (Next (AtStmt cx0 (i + 1)))) :
    Returns (forIn (indexed cx0.sc.d.stmts) (cx0, []) f) (AtStmt cx0 cx0.sc.d.stmts.length) := by
  have run := scan (xs := cx0.sc.d.stmts) (n := 0) (P := AtStmt cx0) (f := f) start (by
    rintro i s mem ⟨cx, p⟩ ⟨L, eq, good⟩
    have e : cx = withLocals cx0 L := eq
    subst e
    exact step i s (by unfold indexed; rw [List.range_eq_range']; exact mem) L p good)
  unfold indexed
  rw [List.range_eq_range']
  rw [Nat.zero_add] at run
  exact run

theorem initial (sc : NameScope) (inv : Inventory) : Good (TCtx.of sc inv) 0 (TCtx.of sc inv).locals [] := by
  refine ⟨fun x hx _ => hx, ?_, fun q hq => nomatch hq⟩
  intro x hx i pt
  change x ∈ headerTy sc at hx
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
  cases pt

set_option maxHeartbeats 4000000 in
/-- The walk ends in the context typing returns, with each local recorded. -/
theorem body {sc : NameScope} {inv : Inventory} (ls : sc.locals = localsOf sc.d) :
    Returns (bodyTy (TCtx.of sc inv)) (fun cx => ∃ L p, cx = withLocals (TCtx.of sc inv) L ∧
      Good (TCtx.of sc inv) sc.d.stmts.length L p) := by
  have ls' : (TCtx.of sc inv).sc.locals = localsOf (TCtx.of sc inv).sc.d := ls
  unfold bodyTy
  refine returnsBind (walk (cx0 := TCtx.of sc inv) ⟨(TCtx.of sc inv).locals, rfl, initial sc inv⟩ ?_) ?_
  · intro i s mem L p good
    have get : (TCtx.of sc inv).sc.d.stmts[i]? = some s := indexed_iff.mp mem
    try dsimp only
    refine returnsAfter fun _ => ?_
    cases kind : s.kind
    case letE x e =>
      try dsimp only
      refine returnsBind (returnsSelf indepExpr) fun m hm => ?_
      cases m with
      | none => exact returnsPure ⟨L, rfl, good.keep⟩
      | some mt =>
        refine returnsPure ⟨L ++ [((x, some i, .block s.scope), _)], rfl, ?_⟩
        refine good.current ls' get Points.one ?_ (fun _ _ k' => by rw [kind] at k'; cases k')
          (fun _ k' => by rw [kind] at k'; cases k')
        intro x' q kind' y hy w eq
        rw [kind] at kind'
        injection kind' with _ he
        subst he
        obtain rfl := List.mem_singleton.mp hy
        have eq' : mt = .owned w := eq
        subst eq'
        exact hm.symm
    case give e =>
      try dsimp only
      refine returnsBind (returnsSelf indepExpr) fun m hm => ?_
      cases m with
      | none =>
        repeat' first
          | exact returnsPure ⟨L, rfl, good.keep⟩
          | dsimp only
          | split
      | some mt =>
        repeat' first
          | exact returnsPure ⟨L, rfl, good.keep⟩
          | exact returnsPure ⟨_, rfl, good.deliver ls' get kind (by assumption) hm⟩
          | dsimp only
          | split
    case letValue x inner =>
      exact returnsPure ⟨L, rfl, good.wait ⟨i, s, x, inner, Nat.lt_succ_self i, get, kind, rfl⟩⟩
    case letProp x e =>
      repeat' first
        | exact returnsPure ⟨L, rfl, good.keep⟩
        | exact returnsPure ⟨_, rfl, good.current ls' get Points.one
            (fun _ _ k' => by rw [kind] at k'; cases k') (fun _ _ k' => by rw [kind] at k'; cases k')
            (fun _ k' => by rw [kind] at k'; cases k')⟩
        | with_reducible refine returnsAfter (fun _ => ?_)
        | dsimp only
        | split
    case letList xs c =>
      try dsimp only
      refine returnsAfter fun ms => ?_
      exact returnsPure ⟨_, rfl, good.current ls' get
        (fun y hy => by obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hy; rfl)
        (fun _ _ k' => by rw [kind] at k'; cases k') (fun _ _ k' => by rw [kind] at k'; cases k')
        (fun _ k' => by rw [kind] at k'; cases k')⟩
    case letDestr q bare bs rest src moved =>
      try dsimp only
      refine returnsBind destrPoints fun out hp => ?_
      exact returnsPure ⟨_, rfl, good.current ls' get hp
        (fun _ _ k' => by rw [kind] at k'; cases k') (fun _ _ k' => by rw [kind] at k'; cases k')
        (fun _ k' => by rw [kind] at k'; cases k')⟩
    case atomicS hs inner =>
      try dsimp only
      refine returnsBind atomicPoints fun out hp => ?_
      exact returnsPure ⟨_, rfl, good.current ls' get hp
        (fun _ _ k' => by rw [kind] at k'; cases k') (fun _ _ k' => by rw [kind] at k'; cases k')
        (fun _ k' => by rw [kind] at k'; cases k')⟩
    case matchS e arms =>
      try dsimp only
      refine returnsBind matchPoints fun out hp => ?_
      exact returnsPure ⟨_, rfl, good.current ls' get hp
        (fun _ _ k' => by rw [kind] at k'; cases k') (fun _ _ k' => by rw [kind] at k'; cases k')
        (fun _ k' => by rw [kind] at k'; cases k')⟩
    case forLoop l x lo hi inner =>
      try dsimp only
      refine returnsAfter fun _ => ?_
      exact returnsPure ⟨_, rfl, good.current ls' get Points.one
        (fun _ _ k' => by rw [kind] at k'; cases k') (fun _ _ k' => by rw [kind] at k'; cases k')
        (fun _ k' => by rw [kind] at k'; cases k')⟩
    all_goals repeat' first
      | with_reducible refine returnsYield ?_
      | with_reducible refine returnsAfter (fun _ => ?_)
      | exact returnsPure ⟨L, rfl, good.keep⟩
      | dsimp only
      | split
  · rintro ⟨cx, p⟩ ⟨L, e, g⟩
    exact returnsPure ⟨L, p, e, g⟩

/-! ## Each value of the final context is asked about -/

/-- What the final context gives of a body local: a move its moved value,
a value initializer's binding a delivery of the value. -/
def Final (cx : TCtx) (i : Nat) (lt : LocalTy) : Prop :=
  ∃ s, cx.sc.d.stmts[i]? = some s ∧
    (∀ x q, s.kind = .letE x (.atom (.move q)) → ∀ w, lt.mt = .owned w →
      (Id.run ((atomTy cx (some i) (.move q)).run {})).1 = some (.owned w)) ∧
    (∀ x inner, s.kind = .letValue x inner → ∀ w, lt.mt = .owned w → ∃ j g e,
      cx.sc.d.stmts[j]? = some g ∧ g.kind = .give e ∧
      (Id.run ((exprTy cx (some j) e).run {})).1 = some (.owned w)) ∧
    (∀ e, s.kind ≠ .give e)

theorem Recorded.final {cx0 : TCtx} {k : Nat} {L : Locals} {i : Nat} {lt : LocalTy}
    (h : Recorded cx0 k L i lt) : Final (withLocals cx0 L) i lt := by
  obtain ⟨_, s, get, move, value, give⟩ := h
  refine ⟨s, get, move, ?_, give⟩
  intro x inner kind w eq
  obtain ⟨j, g, e, _, _, getg, kg, _, ty⟩ := value x inner kind w eq
  exact ⟨j, g, e, getg, kg, ty⟩

private theorem callMem (s : StmtW) (c : CallW) : c ∈ s.calls ↔ ExprW.call c ∈ s.exprs := by
  let calls : ExprW → List CallW := fun
    | .call x => [x]
    | _ => []
  have eq : s.calls = s.exprs.flatMap calls := by
    unfold Modules.StmtW.calls Modules.StmtW.exprs
    cases s.kind <;> simp [calls] <;> first
      | rfl
      | (congr 1; funext x; cases x <;> rfl)
      | (split <;> rfl)
  rw [eq, List.mem_flatMap]
  constructor
  · rintro ⟨e, he, get⟩
    cases e <;> simp [calls] at get
    subst_vars
    exact he
  · exact fun he => ⟨.call c, he, List.mem_cons_self⟩

section
variable {inv : Inventory} {t : Ty} {P : LocatedQuestion → Prop}

theorem covL {A B : List LocatedQuestion} (h : Covered inv A t) : Covered inv (A ++ B) t :=
  h.mono fun _ hx => List.mem_append_left _ hx

theorem covR {A B : List LocatedQuestion} (h : Covered inv B t) : Covered inv (A ++ B) t :=
  h.mono fun _ hx => List.mem_append_right _ hx

theorem covFlat {γ : Type} {xs : List γ} {f : γ → List LocatedQuestion} {a : γ} (ha : a ∈ xs)
    (h : Covered inv (f a) t) : Covered inv (xs.flatMap f) t :=
  h.mono fun _ hx => List.mem_flatMap.mpr ⟨a, ha, hx⟩

theorem covSort {A : List LocatedQuestion} (h : Covered inv A t) : Covered inv (inSourceOrder A) t :=
  h.mono fun _ hx => by
    unfold inSourceOrder
    exact List.mem_mergeSort.mpr hx

theorem covHeader {qs : List LocatedQuestion} {raw : List (Option Nat × LocatedQuestion)}
    {members : List (Nat × LocatedQuestion)} (h : Covered inv qs t) :
    Covered inv (headerQuestions qs raw members) t :=
  h.mono fun _ hx => mem_header (Or.inl hx)

theorem exFlat {γ : Type} {xs : List γ} {f : γ → List LocatedQuestion} {a : γ} (ha : a ∈ xs)
    (h : ∃ y ∈ f a, P y) : ∃ y ∈ xs.flatMap f, P y := by
  obtain ⟨y, hy, py⟩ := h
  exact ⟨y, List.mem_flatMap.mpr ⟨a, ha, hy⟩, py⟩

theorem exOwned {m : Option MT} {w : Ty} {f : Ty → List LocatedQuestion} (hm : m = some (.owned w))
    (h : ∃ y ∈ f w, P y) : ∃ y ∈ (ownedTypeOf m).flatMap f, P y := by
  subst hm
  exact exFlat (by simp [ownedTypeOf]) h

/-- A binding keeps each question it is given and changes only its site
and origin. -/
theorem covBind {cx : TCtx} {S : PlaceTable} {i : Nat} {kind : StmtKind} {sub : Ty → Ty} {bs : List LocatedQuestion}
    (h : ∃ y ∈ bs, y.1.placed = .value t) : Covered inv (bindingSites cx S i kind sub bs) t := by
  obtain ⟨⟨q, site⟩, hq, eq⟩ := h
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hq
  have mem := indexed_iff.mpr hk
  refine Or.inl ?_
  unfold bindingSites
  repeat' split
  all_goals first
    | exact ⟨(q, site), hq, eq⟩
    | (refine ⟨_, List.mem_map.mpr ⟨(k, q, site), mem, rfl⟩, ?_⟩
       dsimp only
       repeat' split
       all_goals exact eq)

end

theorem partsCovered {inv : Inventory} {t : Ty} {locate : Nat → Ty → ValuePlace → Type9At × Modules.Site} :
    ∀ u s, (u, s) ∈ placeStepTys inv t →
      ∃ x ∈ partQuestions inv t locate, x.1.placed = .value u ∧ x.1.site = s := by
  intro u s mem
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp mem
  refine ⟨_, List.mem_map.mpr ⟨(j, u, s), indexed_iff.mpr hj, rfl⟩, ?_⟩
  dsimp only
  cases locate j u s
  exact ⟨rfl, rfl⟩

theorem moveCovered {inv : Inventory} {m : Option MT} {w : Ty} {sub : Ty → Ty} {dest : ValuePlace}
    {site : Modules.Site} (hm : m = some (.owned w)) :
    Covered inv ((ownedTypeOf m).map fun t => (moveQuestion (sub t) dest, site)) (sub w) := by
  subst hm
  exact Or.inl ⟨_, List.mem_map.mpr ⟨w, by simp [ownedTypeOf], rfl⟩, rfl⟩

theorem partsOf {inv : Inventory} {m : Option MT} {w : Ty} {sub : Ty → Ty}
    {locate : Nat → Ty → ValuePlace → Type9At × Modules.Site} (hm : m = some (.owned w)) :
    Covered inv ((ownedTypeOf m).flatMap fun t => partQuestions inv (sub t) locate) (sub w) := by
  subst hm
  exact covFlat (a := w) (by simp [ownedTypeOf]) (Or.inr partsCovered)

theorem resultsCovered {inv : Inventory} {rs : Option (List MT)} {ms : List MT} {w t : Ty}
    {f : Nat × Ty → List LocatedQuestion} (h : rs = some ms) (hw : .owned w ∈ ms)
    (hf : ∀ k, Covered inv (f (k, w)) t) : Covered inv ((indexed (ownedResultTypes rs)).flatMap f) t := by
  subst h
  have mem : w ∈ ownedResultTypes (some ms) := List.mem_filterMap.mpr ⟨_, hw, rfl⟩
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp mem
  exact covFlat (indexed_iff.mpr hk) (hf k)

/-- A call expression's owned value is its call's one result. -/
theorem callResult {cx : TCtx} {pt : Point} {c : CallW} {w : Ty}
    (h : (Id.run ((exprTy cx pt (.call c)).run {})).1 = some (.owned w)) :
    ∃ ms, (Id.run ((callTy cx pt c).run {})).1.1 = some ms ∧ .owned w ∈ ms := by
  have r : Returns (exprTy cx pt (.call c)) (fun m => m = some (.owned w) →
      ∃ ms, (Id.run ((callTy cx pt c).run {})).1.1 = some ms ∧ .owned w ∈ ms) := by
    rw [exprTy]
    refine returnsBind (returnsSelf indepCall) fun r hr => ?_
    obtain ⟨rs, b⟩ := r
    cases rs with
    | none => exact returnsPure fun eq => nomatch eq
    | some ms =>
      cases ms with
      | nil => exact returnsPure fun eq => nomatch eq
      | cons m tl =>
        cases tl with
        | nil =>
          refine returnsPure fun eq => ⟨[m], (congrArg Prod.fst hr).symm, ?_⟩
          cases eq
          exact List.mem_singleton_self _
        | cons _ _ => exact returnsPure fun eq => nomatch eq
  exact r.run {} h

/-! ### The questions about a statement's operands and results -/

section
variable {cx : TCtx} {S : PlaceTable} {i : Nat} {stmt : StmtW} {sub : Ty → Ty} {w : Ty}

theorem atomCovered {e : ExprW} {a : AtomW} (he : e ∈ stmt.exprs) (ha : a ∈ e.atoms)
    (hw : (Id.run ((atomTy cx (some i) a).run {})).1 = some (.owned w)) :
    Covered cx.inv (intermediateQuestions cx S i stmt sub) (sub w) := by
  simp only [intermediateQuestions]
  split
  · simp [Modules.StmtW.exprs, ‹stmt.kind = _›] at he
  · refine covFlat he ?_
    cases e with
    | atom b =>
      obtain rfl : a = b := List.mem_singleton.mp ha
      cases a <;> (try simp only) <;> first
        | exact moveCovered hw
        | exact partsOf hw
    | «infix» op l r site =>
      have side : a = l ∨ a = r := by simpa [Modules.ExprW.atoms] using ha
      cases a <;> rcases side with h | h <;> subst h <;> (try simp only)
      all_goals first
        | exact covL (covL (moveCovered hw))
        | exact covL (covL (partsOf hw))
        | exact covL (covR (moveCovered hw))
        | exact covL (covR (partsOf hw))
    | call c =>
      try simp only
      refine covL (covR (covFlat ha ?_))
      cases a <;> (try simp only) <;> first
        | exact moveCovered hw
        | exact partsOf hw

theorem infixCovered {op : String} {l r : AtomW} {site : Modules.Site} (he : ExprW.infix op l r site ∈ stmt.exprs)
    (hw : (Id.run ((exprTy cx (some i) (.infix op l r site)).run {})).1 = some (.owned w)) :
    Covered cx.inv (intermediateQuestions cx S i stmt sub) (sub w) := by
  simp only [intermediateQuestions]
  split
  · simp [Modules.StmtW.exprs, ‹stmt.kind = _›] at he
  · refine covFlat he ?_
    try simp only
    exact covR (partsOf hw)

theorem callCovered {c : CallW} {ms : List MT} (he : ExprW.call c ∈ stmt.exprs)
    (hr : (Id.run ((callTy cx (some i) c).run {})).1.1 = some ms) (hw : .owned w ∈ ms) :
    Covered cx.inv (intermediateQuestions cx S i stmt sub) (sub w) := by
  simp only [intermediateQuestions]
  split
  · simp [Modules.StmtW.exprs, ‹stmt.kind = _›] at he
  · refine covFlat he ?_
    try simp only
    refine covR (resultsCovered hr hw fun k => ?_)
    try dsimp only
    exact Or.inr partsCovered

end

/-! ### The questions of a function at an instance -/

section
variable {cx : TCtx} {σ : List Ty} {ρ : List CArg} {φ : List FnTy} {w : Ty}

theorem stmtInter {i : Nat} {stmt : StmtW} {t : Ty} (get : cx.sc.d.stmts[i]? = some stmt)
    (h : Covered cx.inv (intermediateQuestions cx (placeSummaries cx.inv) i stmt (Ty.subst σ ρ φ)) t) :
    Covered cx.inv (functionQuestions cx (some (σ, ρ, φ))) t := by
  unfold functionQuestions declarationQuestions
  exact covR (covFlat (indexed_iff.mpr get) (covSort (covR h)))

theorem headerAsked {j : Nat} {x : Modules.Param}
    (mem : (j, x) ∈ indexed (cx.sc.d.header.params ++ cx.sc.d.header.results))
    (hm : paramMT cx.sc x = .owned w) (nr : ∀ p e, w ≠ .run p e) :
    Covered cx.inv (functionQuestions cx (some (σ, ρ, φ))) (Ty.subst σ ρ φ w) := by
  unfold functionQuestions declarationQuestions
  refine covL (covHeader (covR (covFlat mem (Or.inl ?_))))
  dsimp only
  rw [hm]
  dsimp only
  cases w with
  | run p e => exact absurd rfl (nr p e)
  | _ => exact ⟨_, List.mem_singleton_self _, rfl⟩

/-- A local a statement binds is asked about at the statement. -/
theorem localBinding {i : Nat} {stmt : StmtW} {n : String} {sk : ScopeKey} {lt : LocalTy}
    (get : cx.sc.d.stmts[i]? = some stmt) (hl : ((n, some i, sk), lt) ∈ cx.locals)
    (hmt : lt.mt = .owned w) (nr : ∀ p e, w ≠ .run p e)
    (nv : ∀ x inner, stmt.kind ≠ .letValue x inner) (nm : ∀ x p, stmt.kind ≠ .letE x (.atom (.move p)))
    (ng : ∀ e, stmt.kind ≠ .give e) :
    Covered cx.inv (functionQuestions cx (some (σ, ρ, φ))) (Ty.subst σ ρ φ w) := by
  unfold functionQuestions declarationQuestions
  refine covR (covFlat (indexed_iff.mpr get) (covSort (covL (covL (covBind ?_)))))
  split
  all_goals first
    | (exfalso; exact nv _ _ (by assumption))
    | (exfalso; exact nm _ _ (by assumption))
    | (exfalso; exact ng _ (by assumption))
    | skip
  refine exFlat hl ?_
  dsimp only
  try simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [hmt]
  dsimp only
  cases w with
  | run p e => exact absurd rfl (nr p e)
  | _ => exact ⟨_, List.mem_singleton_self _, rfl⟩

/-- A delivery that does not move asks about the value it delivers. -/
theorem giveBinding {j : Nat} {g : StmtW} {e : ExprW} (get : cx.sc.d.stmts[j]? = some g)
    (kind : g.kind = .give e) (nm : ∀ p, e ≠ .atom (.move p))
    (hw : (Id.run ((exprTy cx (some j) e).run {})).1 = some (.owned w)) (nr : ∀ p e, w ≠ .run p e) :
    Covered cx.inv (functionQuestions cx (some (σ, ρ, φ))) (Ty.subst σ ρ φ w) := by
  unfold functionQuestions declarationQuestions
  refine covR (covFlat (indexed_iff.mpr get) (covSort (covL (covL (covBind ?_)))))
  rw [kind]
  cases e
  case atom a =>
    cases a
    case move p => exact absurd rfl (nm p)
    all_goals
      dsimp only
      refine exOwned hw ?_
      cases w with
      | run p e => exact absurd rfl (nr p e)
      | _ => exact ⟨_, List.mem_singleton_self _, rfl⟩
  all_goals
    dsimp only
    refine exOwned hw ?_
    cases w with
    | run p e => exact absurd rfl (nr p e)
    | _ => exact ⟨_, List.mem_singleton_self _, rfl⟩

theorem localCovered {n : String} {i : Nat} {sk : ScopeKey} {lt : LocalTy}
    (hl : ((n, some i, sk), lt) ∈ cx.locals) (hmt : lt.mt = .owned w) (nr : ∀ p e, w ≠ .run p e)
    (fin : Final cx i lt) : Covered cx.inv (functionQuestions cx (some (σ, ρ, φ))) (Ty.subst σ ρ φ w) := by
  obtain ⟨s, get, move, value, nogive⟩ := fin
  cases kind : s.kind
  case letE x e =>
    cases e with
    | atom a =>
      cases a with
      | move q =>
        exact stmtInter get (atomCovered (e := .atom (.move q)) (by simp [Modules.StmtW.exprs, kind])
          List.mem_cons_self (move x q kind w hmt))
      | _ => exact localBinding get hl hmt nr (by simp [kind]) (by simp [kind]) (by simp [kind])
    | _ => exact localBinding get hl hmt nr (by simp [kind]) (by simp [kind]) (by simp [kind])
  case letValue x inner =>
    obtain ⟨j, g, e, getg, kg, he⟩ := value x inner kind w hmt
    by_cases mv : ∃ p, e = .atom (.move p)
    · obtain ⟨p, rfl⟩ := mv
      exact stmtInter getg (atomCovered (e := .atom (.move p)) (by simp [Modules.StmtW.exprs, kg])
        List.mem_cons_self he)
    · exact giveBinding getg kg (fun p h => mv ⟨p, h⟩) he nr
  case give e => exact absurd kind (nogive e)
  all_goals exact localBinding get hl hmt nr (by simp [kind]) (by simp [kind]) (by simp [kind])

/-- Each value of the final context outside a run is asked about, or each
type one step below it is asked about at the place that step gives. -/
theorem covered
    (hdr : ∀ x ∈ cx.locals, x.1.2.1 = none → ∃ prm ∈ cx.sc.d.header.params, x.2.mt = paramMT cx.sc prm)
    (rec : ∀ x ∈ cx.locals, ∀ i, x.1.2.1 = some i → Final cx i x.2)
    (nr : ∀ p e, w ≠ .run p e) (value : ValueType cx w) :
    Covered cx.inv (functionQuestions cx (some (σ, ρ, φ))) (Ty.subst σ ρ φ w) := by
  rcases value with ⟨place, hp⟩ | ⟨i, stmt, get, what⟩
  · rw [fnPlaces, List.mem_append] at hp
    rcases hp with res | loc
    · obtain ⟨x, hx, e⟩ := List.mem_filterMap.mp res
      cases hmx : paramMT cx.sc x with
      | ref k =>
        rw [hmx] at e
        cases e
      | unread _ =>
        rw [hmx] at e
        cases e
      | owned t =>
        rw [hmx] at e
        have tw : t = w := (Prod.mk.inj (Option.some.inj e)).1
        rw [tw] at hmx
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (List.mem_append_right cx.sc.d.header.params hx)
        exact headerAsked (indexed_iff.mpr hj) hmx nr
    · obtain ⟨⟨⟨n, pt, sk⟩, lt⟩, hl, e⟩ := List.mem_filterMap.mp loc
      dsimp only at e
      cases hmt : lt.mt with
      | ref k =>
        rw [hmt] at e
        cases pt <;> cases e
      | unread _ =>
        rw [hmt] at e
        cases pt <;> cases e
      | owned t =>
        rw [hmt] at e
        cases pt with
        | none =>
          have tw : t = w := (Prod.mk.inj (Option.some.inj e)).1
          obtain ⟨prm, hprm, eqm⟩ := hdr _ hl rfl
          have hm : paramMT cx.sc prm = .owned w := by
            rw [← tw, ← hmt]
            exact eqm.symm
          obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (List.mem_append_left cx.sc.d.header.results hprm)
          exact headerAsked (indexed_iff.mpr hj) hm nr
        | some i =>
          have tw : t = w := (Prod.mk.inj (Option.some.inj e)).1
          rw [tw] at hmt
          exact localCovered hl hmt nr (rec _ hl i rfl)
  · rcases what with ⟨e, he, hw | ⟨a, ha, hw⟩⟩ | ⟨c, hc, ms, hr, hw⟩
    · cases e with
      | atom a => exact stmtInter get (atomCovered he List.mem_cons_self hw)
      | «infix» op l r site => exact stmtInter get (infixCovered he hw)
      | call c =>
        obtain ⟨ms, hr, hm⟩ := callResult hw
        exact stmtInter get (callCovered he hr hm)
    · exact stmtInter get (atomCovered he ha hw)
    · exact stmtInter get (callCovered ((callMem stmt c).mp hc) hr hw)

end

end RootInstances
end L3

open L3 L3.RootInstances in
/-- The instance checks of a successful entry hold, and each root outside a
run takes a place it is proved to hold [TYPE-9]. -/
theorem rootInstanceChecks_of (verdicts : ModuleVerdictSources) : RootInstanceChecks := by
  intro e
  refine ⟨rootChecks verdicts e, ?_⟩
  intro i reach t root concrete
  obtain ⟨sel, u, passed⟩ := e.modules
  have decls : Declarations e.inv := (verdicts e.pr e.l3 sel e.p u passed).1.1
  obtain ⟨sc, w, defined, value, rfl⟩ := root
  obtain ⟨m, f, d, defn, rfl⟩ := defined
  have scope : instanceScope e.pr e.l3 e.p i.fn = some (NameScope.of e.pr e.l3 e.p m f d) := by
    simp only [instanceScope, defn]
  obtain ⟨_, _, _, acc⟩ := (rootChecks verdicts e i reach).1 _ scope
  have nr : ∀ p e', w ≠ .run p e' := by
    rintro p e' rfl
    exact notRun concrete p (Ty.subst (typeParts i.args) (constants i.args) (fnParts i.args) e')
      (by simp only [AtInstance, Ty.subst])
  have fin : ∃ L p, (typeDecl (NameScope.of e.pr e.l3 e.p m f d) e.inv).2 =
      withLocals (TCtx.of (NameScope.of e.pr e.l3 e.p m f d) e.inv) L ∧
      Good (TCtx.of (NameScope.of e.pr e.l3 e.p m f d) e.inv) d.stmts.length L p :=
    (body (sc := NameScope.of e.pr e.l3 e.p m f d) (inv := e.inv) rfl).run
      ((headerFaults (TCtx.of (NameScope.of e.pr e.l3 e.p m f d) e.inv)).run {}).2
  change ValueType (typeDecl _ e.inv).2 w at value
  generalize (typeDecl (NameScope.of e.pr e.l3 e.p m f d) e.inv).2 = cx at fin value acc
  obtain ⟨L, p, rfl, good⟩ := fin
  have hdr : ∀ x ∈ (withLocals (TCtx.of (NameScope.of e.pr e.l3 e.p m f d) e.inv) L).locals,
      x.1.2.1 = none → ∃ prm ∈ d.header.params,
        x.2.mt = paramMT (withLocals (TCtx.of (NameScope.of e.pr e.l3 e.p m f d) e.inv) L).sc prm := by
    intro x hx pt
    have hx0 : x ∈ headerTy (NameScope.of e.pr e.l3 e.p m f d) := good.header x hx pt
    obtain ⟨prm, hprm, rfl⟩ := List.mem_map.mp hx0
    exact ⟨prm, hprm, rfl⟩
  have cov := covered (σ := typeParts i.args) (ρ := constants i.args) (φ := fnParts i.args) hdr
    (fun x hx k pt => (good.body x hx k pt).final) nr value
  exact holds_of_covered (placementDecides_of summaryFixedPoint) decls (fun x hx => acc x.1 x.2 hx)
    ⟨concrete.1, concrete.2.1⟩ (notRun concrete) cov

end Kernel
