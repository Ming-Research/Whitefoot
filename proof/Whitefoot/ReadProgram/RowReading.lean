module

public import Whitefoot.ReadProgram.ScalarReading
public import Whitefoot.TypingWalk

/-! # Operation results at the boundary with the typing walk

The walk looks up a result by the spelling, the written arguments and
the operand types. The state reader asks the original expression at its
span. Compare these two static answers without evaluating any operands.
-/

@[expose] public section


namespace Kernel.ReadProgram.Laws

local instance : DecidableEq Ty := Ty.decEq

abbrev Lookup := String → List String → List Ty → Option Ty

/-- Only the successful answers in the operation clause of SourceTypes.Sound
are needed here. -/
def ResultsFit (row : Lookup) (I : ChapterInput) : Prop :=
  ∀ name args ts t ws w, row name args ts = some t → allFit I.cells ts ws = true →
    tableOperation name args ws = .ok w → fitsTy I.cells t w = true

theorem resultsFit_of_sound {b : Built} {o : Outer} {sel : Selected} {I : ChapterInput} {x : SourceTypes Ty}
    (sound : x.Sound I.cells (rowInputs b o sel) b.source) : ResultsFit x.row I := by
  intro name args ts t ws w lookup fit answer
  have h := sound.operation name args ts t ws lookup fit
  change (match tableOperation name args ws with
    | .ok v => fitsTy I.cells t v = true
    | .error why => stuckOwner why ≠ some .typing) at h
  rw [answer] at h
  exact h

variable (b : Built) (o : Outer) (p : RowParams) (I : ChapterInput)
local notation "sp" => stateParams b o p I
local notation "σ" => I.chapterSetting

/-- Compare the original span with the same row key that the state uses.
Reference arguments have no owned values in TypedAs. -/
def agrees (row : Lookup) (f : SourceFn) (x : SPos × Tree) : Bool :=
  match rowApplied p b.source x.2, (sp).exprTy f x.1 x.2 with
  | some (r, args), some ty =>
    ((args.map (operandTy (sp) f x.1)).mapM (fun t : Option MT => t.bind MT.ownedTy?)).all fun ts =>
      (row (rowKeyParts r).1 (rowKeyParts r).2 ts).map MT.owned == some (show MT from ty)
  | _, _ => true

private theorem values {ts : List MT} {ws : List Owned} (typed : TypedAs σ ts ws) :
    ∃ us, (ts.map some).mapM (fun t : Option MT => t.bind MT.ownedTy?) = some us ∧ allFit I.cells us ws = true := by
  induction ts generalizing ws with
  | nil =>
    have eq := List.eq_nil_of_length_eq_zero typed.1
    subst ws
    exact ⟨[],rfl,rfl⟩
  | cons t ts ih =>
    rcases ws with _ | ⟨w, ws⟩
    · cases typed.1
    have h : I.typed w t = true := typed.2 (w,t) List.mem_cons_self
    obtain ⟨us,read,fit⟩ := ih (ws := ws)
      ⟨Nat.succ.inj typed.1, fun a mem => typed.2 a (List.mem_cons_of_mem _ mem)⟩
    cases t with
    | owned t =>
      refine ⟨t :: us, ?_, Bool.and_eq_true_iff.mpr ⟨h, fit⟩⟩
      simp only [List.map_cons, List.mapM_cons, read]
      rfl
    | _ => cases h

/-- Only signatures with a typed input and a successful evaluation
need a result comparison. The witness value need not be the one used
by the consumer. -/
def ReturningRows (row : Lookup) : Prop :=
  ∀ f ∈ b.source.fns, ∀ x ∈ typedExprs f, ∀ key args ts,
    rowApplied p b.source x.2 = some (key,args) →
    args.map (operandTy sp f x.1) = (ts : List MT).map some →
    (∃ vs, TypedAs σ ts vs ∧ ((σ).apply key vs).isSome = true) →
    agrees b o p I row f x = true

theorem TypesRead.rows_returning (row : Lookup) (sound : ResultsFit row I)
    (same : ReturningRows b o p I row) :
    ∀ f ∈ b.source.fns, ∀ x ∈ typedExprs f, ∀ (r : String) (args : List Tree) (ty : MT)
      (ts : List MT) (ws : List Owned) (w : Owned),
    rowApplied p b.source x.2 = some (r,args) → (sp).exprTy f x.1 x.2 = some ty →
    args.map (operandTy (sp) f x.1) = ts.map some → TypedAs σ ts ws →
    (σ).apply r ws = some w → (σ).typed w ty = true := by
  intro f hf x hx r args ty ts ws w applied expression operands typed result
  have eq := same f hf x hx r args ts applied operands ⟨ws,typed,by rw [result]; rfl⟩
  obtain ⟨us, read, fit⟩ := values I typed
  unfold agrees at eq
  rw [applied, expression] at eq
  dsimp only at eq
  rw [operands] at eq
  erw [read] at eq
  have found : (row (rowKeyParts r).1 (rowKeyParts r).2 us).map MT.owned = some ty := eq_of_beq eq
  obtain ⟨t, lookup, rfl⟩ := Option.map_eq_some_iff.mp found
  change (tableOperation (rowKeyParts r).1 (rowKeyParts r).2 ws).toOption = some w at result
  cases h : tableOperation (rowKeyParts r).1 (rowKeyParts r).2 ws <;> rw [h] at result <;> cases result
  exact sound _ _ _ _ _ _ lookup fit h

theorem TypesRead.rows_of_lookup (row : Lookup) (sound : ResultsFit row I)
    (same : (b.source.fns.all fun f => (typedExprs f).all (agrees b o p I row f)) = true) :
    ∀ f ∈ b.source.fns, ∀ x ∈ typedExprs f, ∀ (r : String) (args : List Tree) (ty : MT)
      (ts : List MT) (ws : List Owned) (w : Owned),
    rowApplied p b.source x.2 = some (r,args) → (sp).exprTy f x.1 x.2 = some ty →
    args.map (operandTy (sp) f x.1) = ts.map some → TypedAs σ ts ws →
    (σ).apply r ws = some w → (σ).typed w ty = true := by
  apply TypesRead.rows_returning b o p I row sound
  intro f hf x hx _ _ _ _ _ _
  exact List.all_eq_true.mp (List.all_eq_true.mp same f hf) x hx

end Kernel.ReadProgram.Laws
