module

public import Whitefoot.DescribeProof.Expressions.ExchangeSite
public import Whitefoot.DescribeProof.Expressions.ExchangeJoins
public import Whitefoot.DescribeProof.Expressions.ExchangeKeys
public import Whitefoot.DescribeProof.Forms.Closed
public import Whitefoot.DescribeProof.KnownReferents.PlainRoots
public import Whitefoot.OwnProofs.ReservedBindings

/-!
# No operand of an exchange refers to a binding that holds a reference [REF-1, OP-11]

A reference is formed to no binding that holds one, so neither destination of an
exchange lies in one. The state says it of each root but those the machine names
(`edge_unreferred`), and no such root holds a value in the store the operands are
read from (`ExchangeSite.reserved_unheld`).
-/

@[expose] public section


namespace Kernel.DescribeProof

open StateProof StateProof.Extend FormsProof HeldReferences KnownReferents

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {m : Machine SourcePt} {prior : List (Machine SourcePt)}

/-- No reference of a state on an edge is to a root that holds one, but for the roots
the machine names. -/
theorem edge_unreferred (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    {s : StrandId} {f : Frame SourcePt} {acts : List (Act (R.setting src))} {st : State (R.setting src)}
    {a : ArrivalAt (R.setting src)} {held : SValuation → Prop} (edge : OnEdge R src m prior s f acts st a held) :
    Unreferred st := by
  obtain ⟨T, _, pre, _, _, listed, rfl, origin, _⟩ := edge
  rw [List.append_assoc] at listed
  have formed := (RootTypes.formed_append (transfers_formed R src accepts reads _ _ _ listed)).1
  have constants : ∀ x ty n, (R.setting src).constant x = some (ty, n) → (R.setting src).referent ty = none :=
    fun x ty n e => (reads.constants x ty n e).1
  have wf := wellFormed_iff.1 (origin.formals accepts reads laws).1
  cases origin with
  | point _ _ state _ =>
    obtain ⟨c, g⟩ := state_unreferred accepts reads laws state
    exact (unreferred_acts laws constants wf c g formed).2
  | called q before after info S inputs args a1 targs own r into state _ _ _ _ _ =>
    obtain ⟨_, ok, call⟩ := call_transfer accepts reads into state
    obtain ⟨c, g⟩ := state_unreferred accepts reads laws state
    have w := wellFormed_iff.1 (Formed.accepted_wellFormed R src accepts reads laws _ _ state)
    obtain ⟨c, g⟩ := unreferred_acts laws constants w c g ok
    exact (unreferred_acts laws constants wf ((stores_call _ info).clear c)
      (g.same (RootTypes.rootTyOf_call laws (RootTypes.applyAll_wf laws w ok) call) fun _ => stores_call _ info) formed).2

/-- Where the operands of an exchange are read, no root the machine names holds a
reference. -/
theorem ExchangeSite.reserved_unheld {w : Witness R} {permits : HostPermits}
    (h : DescribePremises w permits src env start received) (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior) (u : ExchangeSite R src m prior) {r : String}
    (machine : RootTypes.Machine r)
    (admits : ∃ v, u.out v ∧ CoversUnder (R.setting src) ((u.st.applyAll u.as).applyAll u.bs) u.endWalk v)
    {loc : Place} {held : Held} (placed : u.endWalk.place r = some loc) (stored : u.endWalk.store.get? loc = some held)
    (refers : held.targets.isNone = false) : False := by
  have only : ActsOnly r := by
    obtain ⟨word, mem, q, rfl⟩ := machine
    unfold RootTypes.machineWords at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact ⟨q, .inr (.inl rfl)⟩
    · exact ⟨q, .inr (.inr rfl)⟩
    · exact ⟨q, .inl rfl⟩
  obtain ⟨v, before, cover⟩ := admits
  rcases u.located.last.placed v before cover r with same | ⟨bad, _⟩
  · rw [same, reading_place only.bound] at placed
    cases placed
    obtain ⟨store, prefix_, kept, _⟩ := u.located.stands.stands
    have runs := h.runsAt free (newest_reached so.execution)
    obtain ⟨good, run⟩ := row_runs runs u.ready u.found
    obtain ⟨fn, j, body, node, input, point, bodyAt, nodeAt, state⟩ := RowPart.node_of good run
    let part := RowPart.ofPrefix good (h.tries free).attempts run point bodyAt nodeAt state prefix_
    have empty := part.reserved_empty
      (rowEventsAgree_of_shared rowEventsAgreeShared fun _ _ _ _ _ R => allAgree_of_agreeing returnAgrees R)
      (fun m' reach' => (allAgree_of_agreeing returnAgrees _ m' reach').agree) only.percent
    have root : store.root? (.binding u.f.readAct r) = some held :=
      EventCut.exchange_bound_reference kept stored refers
    rw [Others.read_ready runs.toLandsAt u.ready] at root
    have empty : store.root? (.binding u.f.act r) = none := empty
    rw [empty] at root
    cases root
  · exact bad only.bound

end Kernel.DescribeProof
