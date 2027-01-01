module

public import Whitefoot.CallProof.GivenNames
public import Whitefoot.CallProof.CopyValues
public import Whitefoot.CallProof.StateReach
public import Whitefoot.CallProof.MemberRuns

/-! # The operands of installed members, from the names their launch gave

An access of a member outside what it began is at a binding that the launch
gave it by name, or under a place that a reference it was lent names. The
launch gives the operand of the first kind: the input with its home, the value
the entry binds and the selection of the whole binding (`InputOperands`), with
the reading of that name at the launch's point (`NamesWhole`). For the second
kind the execution shows which binding held the reference as the member began
(`InputReach.Lent`).
-/

@[expose] public section


namespace Kernel.CallProof

open InputOperands ReadyArrivalsProof

variable {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K] {prog : Prog T K} {c : Started SiteCode} {env : Env}
  {r : Realization T SourcePt} {ms : Nat → Machine SourcePt} {p : Nat}

/-- What the steps and the source reading still owe of the accesses that
installed members make outside themselves.

- `copies`: no row stores a reference at a member's copy of a cell. The machine
  stores none there either, so no copy ever holds one (`InputReach.holdNone`).
- `states`: a row uses the state of an object only where its own frame opened
  it or a binding of its frame holds a reference over the place. So a member
  borrowed each state it was passed (`InputReach.borrowed`).
- `nodes`: the node of the frame that makes an access for a member contributes
  a path over it to the row of the function whose body the member runs. The
  execution gives the frame (`member_runs`). -/
structure WrapperReads (prog : Prog T K) (c : Started SiteCode) (env : Env)
    (r : Realization T SourcePt) (ms : Nat → Machine SourcePt) (p : Nat) : Prop where
  copies : InputReach.RowsSpareCopies c env (ms p)
  states : InputReach.RowsTakeStates c env r (ms p)
  nodes : MemberNodesCover prog c r env ms p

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
    (whole : NamesWhole c.code r) (callee : CalleeRows.Inputs c ty) (causes : CausePremises prog c r env ms p)
    (tokens : ∀ f ∈ c.code.base.source.fns, FnNamesOf Unplaced f)
    (stay : 0 < p → RowsStayLocalIn c env (ms p)) (names : 0 < p → CopiesUnnamedIn c env (ms p)) :
    WrapperOperands prog c env r ms p := by
  intro t n s x a j z st g A lt made named ordinary begins jp below passed wrapper
  have run := causes.run
  obtain ⟨_, _, _, _, _, _, _, _, launch, member, _⟩ := WrapperInput.launchOfWrapper run begins jp wrapper
  obtain ⟨_, _, _, _, there, plain⟩ := launch_node run causes.laid causes.paths jp begins.running launch.1 member
  refine ⟨?_, reads.nodes.parent causes lt made named ordinary begins jp there plain below⟩
  rintro entries cells next y i entry at_ index rfl
  by_cases given : ∃ name d, Supplied g entry name d ∧ a.place.root = .binding d name
  · obtain ⟨name, d, given, root⟩ := given
    have fresh : ∀ arg ∈ g.point.refs, arg.1 ≠ "%arg." ++ name := fun arg mem =>
      saved_apart callee (run.before (Nat.le_of_lt jp)) begins.running tokens arg mem name
    obtain ⟨fn, k, site, resolved⟩ := whole _ _ (GivenNames.supplied_given at_ index given fresh)
    exact .inl (ofBinding at_ index given fresh site resolved root)
  refine .inr ?_
  have after : j < t + 1 := by
    obtain ⟨e, le, first⟩ := WrapperInput.readyAt run begins jp lt made below
    exact Nat.lt_of_lt_of_le first.after (Nat.le_succ_of_le le)
  have upto : t + 1 ≤ p := lt
  have pos : 0 < p := Nat.zero_lt_of_lt lt
  have copies := InputReach.holdNone run (names pos) (stay pos) reads.copies
  have S : InputReach.Setting c env ms j (t + 1) (y, 0) :=
    ⟨run.before upto, InputReach.stay_before (stay pos) (run.reaches upto (Nat.le_refl p)),
      ⟨_, _, _, begins⟩, after, fun u R h early => copies u R h (Nat.lt_of_lt_of_le early upto)⟩
  have under : BegunFrom c env ms (t + 1) (y, 0) x := by
    obtain ⟨u, look, act⟩ := made.actor
    refine begun_at run upto below ?_
    exact allocated_along (run.started (Nat.le_of_lt lt)) (run.reaches (Nat.le_succ t) upto)
      (actor_allocated (run.started (Nat.le_of_lt lt)) (List.mem_of_find?_eq_some look) act)
  rcases passed.2 with ⟨d, name, root, _⟩ | ⟨o, root, opened, created⟩
  case inr =>
    refine InputReach.borrowed S (InputReach.takes_before reads.states (run.reaches upto (Nat.le_refl p))) made named
      under root ?_ ?_ (launched_noResult run jp begins at_.1)
    · rintro ⟨u, w, f, fn, k, s', le, hw, hf, from_, site, store, opens⟩
      exact opened ⟨u, w, f, fn, k, s', le, hw, hf, from_.mono upto, site, store, opens⟩
    · rintro ⟨u, s', w, v, le, step, event, look, act, from_⟩
      exact created ⟨u, s', w, v, le, step, event, look, act, from_.mono upto⟩
  rcases S.access (Nat.lt_succ_self t) made under with reached | copy | result
  · rcases reached d name root with own | copy | lent
    · exact (passed.not_own root (own.mono upto)).elim
    · exact (passed.1 copy.root).elim
    · exact lent
  · exact (passed.1 copy).elim
  · exact (launched_noResult run jp begins at_.1 result).elim

#print axioms launched_noResult
#print axioms WrapperReads.operands

end Kernel.CallProof
