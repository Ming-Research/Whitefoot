module

public import Whitefoot.CallProof.InputOperands
public import Whitefoot.CallProof.InputReach

/-! # The operands of installed members, from the names their launch gave

An access of a member outside what it began is at a binding that the launch
gave it by name, or under a place that a reference it was lent names. The
launch gives the operand of the first kind: the input with its home, the value
the entry binds and the selection of the whole binding (`InputOperands`). For
the second kind the reading resolves the reference (`WrapperReads.lent`), and
the execution shows where the reference was held (`InputReach.Lent`).
-/

@[expose] public section


namespace Kernel.CallProof

open InputOperands ReadyArrivalsProof

variable {T K : Type} [DecidableEq T] {prog : Prog T K} {c : Started SiteCode} {env : Env}
  {r : Realization T SourcePt} {ms : Nat → Machine SourcePt} {p : Nat}

/-- What the source reading says of the accesses that installed members make
outside themselves.

- `bare`: a name the launch gave a member resolves, unprojected, to its whole
  binding, where the member accesses the binding.
- `lent`: any other access has an operand at the launch. One at a binding lies
  under a place the member was lent.
- `parents`: the launch's node contributes the access to the row of the function
  that launched the member. -/
structure WrapperReads (prog : Prog T K) (c : Started SiteCode) (env : Env)
    (r : Realization T SourcePt) (ms : Nat → Machine SourcePt) (p : Nat) : Prop where
  bare : ∀ t n s x a j st g entries cells next y i entry name d, t < p → MadeAt ms t n s x a →
    BegunFrom c env ms p (y, 0) x → WrapperInput.InstalledAt c env ms p j st g entries cells next y i →
    entries[i]? = some entry → Supplied g entry name d → a.place.root = .binding d name →
    ∃ fn k raw, r.site g.point = some (fn, k) ∧
      (r.states fn k).resolve ⟨.binding name, raw⟩ = some (.path ⟨.binding name, []⟩)
  lent : ∀ t n s x a j z st g entries cells next y i entry, t < p → MadeAt ms t n s x a →
    ¬ OwnRelease (ms t) s a → ¬ PassedHandBack c r env ms t n s x a →
    BeginsAt c env (ms j) z st g (ms (j + 1)) (y, 0) → j < p →
    BegunFrom c env ms p (y, 0) x → PassedTo c env r ms p (y, 0) t a.place →
    ¬ FunctionAt c env ms p (y, 0) → WrapperInput.InstalledAt c env ms p j st g entries cells next y i →
    entries[i]? = some entry → (∀ name d, Supplied g entry name d → a.place.root ≠ .binding d name) →
    (∀ d name, a.place.root = .binding d name → InputReach.Lent ms j p (y, 0) a.place) →
    InputOperand r ms j g (y, 0) entry a
  parents : ∀ t n s x a j z st g A, t < p → MadeAt ms t n s x a → ¬ OwnRelease (ms t) s a →
    ¬ PassedHandBack c r env ms t n s x a →
    BeginsAt c env (ms j) z st g (ms (j + 1)) A → j < p →
    BegunFrom c env ms p A x → PassedTo c env r ms p A t a.place →
    ¬ FunctionAt c env ms p A → ParentPath prog c r env ms p j t g a

/-- An activation that a launch begins has no destination for a result, in
either schedule. -/
theorem launched_noResult (run : RunTo c env ms p) {j : Nat} (jp : j < p) {z : StrandId} {st : Strand SourcePt}
    {g : Frame SourcePt} {A : ActId} (begins : BeginsAt c env (ms j) z st g (ms (j + 1)) A)
    {entries : Launch.Entries SourcePt} {cells : List Cell} {next : SourcePt}
    (site : AtSite c (ms j) st g entries cells next) {d : Place} : ¬ InResult (ms (j + 1)) A d := by
  rintro ⟨_, result, _⟩
  obtain ⟨_, _, _, _, _, _, row⟩ := site
  rcases result_named run jp begins result with ⟨_, ⟨_, _, _, row'⟩, _, mem, _⟩ | ⟨⟨_, _, _, _, _, _, row'⟩, _⟩
  · cases row.symm.trans row'
    cases mem
  · cases row.symm.trans row'

/-- **The operands of the installed members.** The launch and the execution
give each part that does not rest on how the source reads a reference. -/
theorem WrapperReads.operands {ty : SourceTyping} (reads : WrapperReads prog c env r ms p)
    (callee : CalleeRows.Inputs c ty) (run : RunTo c env ms p)
    (tokens : ∀ f ∈ c.code.base.source.fns, FnNamesOf Unplaced f)
    (stay : 0 < p → RowsStayLocalIn c env (ms p)) : WrapperOperands prog c env r ms p := by
  intro t n s x a j z st g A lt made named ordinary begins jp below passed wrapper
  refine ⟨?_, reads.parents t n s x a j z st g A lt made named ordinary begins jp below passed wrapper⟩
  rintro entries cells next y i entry at_ index rfl
  by_cases given : ∃ name d, Supplied g entry name d ∧ a.place.root = .binding d name
  · obtain ⟨name, d, given, root⟩ := given
    obtain ⟨fn, k, raw, site, resolved⟩ := reads.bare t n s x a j st g entries cells next y i entry name d lt made
      below at_ index given root
    exact ofBinding at_ index given
      (fun arg mem => saved_apart callee (run.before (Nat.le_of_lt jp)) begins.running tokens arg mem name)
      site resolved root
  · refine reads.lent t n s x a j z st g entries cells next y i entry lt made named ordinary begins jp below passed
      wrapper at_ index (fun name d supplied root => given ⟨name, d, supplied, root⟩) ?_
    intro d name root
    have S : InputReach.Setting c env ms j p (y, 0) :=
      ⟨run, stay (Nat.zero_lt_of_lt lt), ⟨_, _, _, begins⟩, jp⟩
    rcases S.access lt made below with reached | result
    · rcases reached d name root with own | copy | lent
      · exact (passed.not_own root own).elim
      · exact (passed.1 copy).elim
      · exact lent
    · exact (launched_noResult run jp begins at_.1 result).elim

#print axioms launched_noResult
#print axioms WrapperReads.operands

end Kernel.CallProof
