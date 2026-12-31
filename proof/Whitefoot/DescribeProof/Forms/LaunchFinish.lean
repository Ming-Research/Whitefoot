module

public import Whitefoot.DescribeProof.ClauseReads.InPlace
public import Whitefoot.DescribeProof.Forms.HeldSlots

/-!
# The control after a start's arguments (part L8, #2123)

A supplied function checks parameter modes and builds the entry copies of
reference parameters. A start requires owned arguments, so if it succeeds
there are no such copies. The check happens after all operands are read.
-/

@[expose] public section


namespace Kernel.FormsProof

/-- The continuation either rejects the call for a reason outside operations
or starts with the values just evaluated, paired in order. -/
def LaunchFinish (names : List String) (dest : Option Place) (n : SourcePt)
    (k : List Held → Row SourcePt) : Prop :=
  ∀ hs, (∃ why, k hs = .outside why ∧ stuckOwner why ≠ some .operations) ∨
    ∃ entry walk vs, k hs = .finish (.start entry (names.zip hs) dest n walk) ∧
      ownedAll ((names.zip hs).map (·.2)) = some vs

private theorem pass_error : ∀ {ps : List (String × PassMode)} {hs : List Held} {why : String},
    passArgs ps hs = .error why → stuckOwner why ≠ some .operations
  | [], [], _, h => by cases h
  | [], _ :: _, _, h => by cases h; decide +kernel
  | _ :: _, [], _, h => by cases h; decide +kernel
  | (x, mode) :: ps, v :: hs, _, h => by
    rw [passArgs] at h
    split at h
    · rename_i rest
      cases h
      exact pass_error rest
    · split at h <;> cases h <;> decide +kernel

private theorem passed_owned : ∀ {ps : List (String × PassMode)} {hs : List Held} {args : List (String × Held)},
    passArgs ps hs = .ok args → (∀ z ∈ args, ∃ v, z.2 = .owned v) →
      referencesOf ps = [] ∧ args = (ps.map (·.1)).zip hs
  | [], [], _, h, _ => by cases h; exact ⟨rfl, rfl⟩
  | [], _ :: _, _, h, _ => by cases h
  | _ :: _, [], _, h, _ => by cases h
  | (x, mode) :: ps, v :: hs, _, h, owned => by
    rw [passArgs] at h
    split at h
    · cases h
    · rename_i rest ok
      split at h <;> cases h
      all_goals
        obtain ⟨w, value⟩ := owned _ List.mem_cons_self
        try cases value
      obtain ⟨none_, eq⟩ := passed_owned ok fun z mem => owned z (List.mem_cons_of_mem _ mem)
      exact ⟨by simpa [referencesOf] using none_, by rw [eq]; rfl⟩

/-- The continuation used by the source row of a supplied instance. -/
def instanceFinish (t : CallTarget) (dest : Option Place) (n : SourcePt) (hs : List Held) : Row SourcePt :=
  withPassed t.params hs fun args =>
    match ownedAll (args.map (·.2)) with
    | none => .outside "a starting call's argument that is a reference"
    | some _ =>
      match t.kind with
      | .supplied entry => .finish (.start entry args dest n (if dest.isNone then some t.release else none))
      | .host .. => .outside "a start of a host function"

/-- With a successor present, only the target kind determines whether
the row starts the supplied function or rejects a host start. -/
theorem start_target_row (prm : RowParams) (src : Source) (act : ActId)
    (scope : List (String × String)) (fuel : Nat) (t : CallTarget) (args : List Tree)
    (dest : Option Place) (n : SourcePt) :
    startTargetRow (fun q _ => q) prm src act scope fuel t args dest (some n) =
      withAtoms prm src act scope fuel args (instanceFinish t dest n) := by
  unfold startTargetRow
  apply congrArg (withAtoms prm src act scope fuel args)
  funext hs
  unfold instanceFinish
  cases kind : t.kind <;> rfl

theorem instance_finish (t : CallTarget) (dest : Option Place) (n : SourcePt) :
    LaunchFinish (t.params.map (·.1)) dest n (instanceFinish t dest n) := by
  intro hs
  unfold instanceFinish withPassed
  cases passed : passArgs t.params hs with
  | error why => exact .inl ⟨why, rfl, pass_error passed⟩
  | ok args =>
    dsimp only
    split
    · exact .inl ⟨_, rfl, by decide +kernel⟩
    · rename_i vs owned
      obtain ⟨none_, eq⟩ := passed_owned passed fun z mem =>
        ownedAll_values owned (List.mem_map_of_mem (List.mem_append_left _ mem))
      have same : boundArgs (referencesOf t.params) args = (t.params.map (·.1)).zip hs := by
        simp [boundArgs, none_, eq]
      rw [same] at owned ⊢
      split
      · exact .inr ⟨_, _, vs, rfl, owned⟩
      · exact .inl ⟨_, rfl, by decide +kernel⟩

end Kernel.FormsProof
