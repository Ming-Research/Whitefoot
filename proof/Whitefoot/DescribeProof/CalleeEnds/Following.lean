module

public import Whitefoot.DescribeProof.CalleeEnds.Incoming

/-!
# Following a result along the actual trace (part L8, #2189)

At a machine point the result is already present if the row is finishing.
At a continuation the caller may still need to construct an error. Keep
the suffix separate so the same induction covers an edge to an exit.
-/

@[expose] public section


namespace Kernel.DescribeProof.CalleeEnds

open FormsProof RootTypes

variable {R : Reader} {src : SourceProgram} {f : SourceFn} {p q : SPt}
  {prior after : SValuation → Prop} {ex : SymExit} {ty : (R.setting src).Ty}

def ReadyValue (R : Reader) (src : SourceProgram) (f : SourceFn) (ex : SymExit)
    (ty : (R.setting src).Ty) (p : SPt) (prior : SValuation → Prop) : Prop :=
  ∀ (pt : SourcePt) (s : Tree), p = SPt.of pt → pt.fn = f.name → pt.caller = none →
    stmtAt f.body pt.pos = some s → FinishingAt s pt.phase →
    statementExit (R.params src) (R.stateParams src) (R.source src) f pt.pos (RootTypes.rowStmt f pt.pos s) = some ex →
    ∀ st, stateAt (R.symbolic src) (R.derives src) p = some st → ExitValue st prior ex ty

def Following (R : Reader) (src : SourceProgram) (f : SourceFn) (ex : SymExit)
    (ty : (R.setting src).Ty) (q : SPt) (after : SValuation → Prop) : Prop :=
  ReadyValue R src f ex ty q after ∧
  ∀ p before info post suffix, SymCode.into (R.symbolic src) q = .continuation p before info post →
    (∀ prior, ReadyValue R src f ex ty p prior →
      Forwards ex ty info ∨ Failure ex ty post ∨ Failure ex ty suffix) →
    ∀ st, stateAt (R.symbolic src) (R.derives src) q = some st → Supplies st after ex ty suffix

theorem supply_input (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (hf : f ∈ (R.source src).fns) (result : ((R.stateParams src).declared f.name).map (·.resultTy) = some ty)
    {pt : SourcePt} {s : Tree} (stands : stmtAt f.body pt.pos = some s) (finish : FinishingAt s pt.phase)
    (record : statementExit (R.params src) (R.stateParams src) (R.source src) f pt.pos
      (RootTypes.rowStmt f pt.pos s) = some ex)
    (ih : Following R src f ex ty p prior) {st : State (R.setting src)}
    (state : stateAt (R.symbolic src) (R.derives src) p = some st) {acts : List (Act (R.setting src))}
    (input : InputOf (R.params src) (R.stateParams src) (R.source src) f pt p acts) :
    Supplies st prior ex ty acts := by
  obtain ⟨e, he, rfl, pair⟩ := input
  obtain ⟨same, need⟩ := input_position he stands finish
  rw [same] at stands record
  obtain ⟨_, fn, caller, _⟩ := Formed.edge_at _ _ _ _ (Formed.live_edge he).1
  obtain ⟨base, atBase⟩ := reached_state accepts reads hf (pt := e.src) (List.contains_iff_mem.1 (List.mem_filter.1 he).2)
  have give := fun (v : SValuation → Prop) =>
    edge_delivery (prior := v) accepts reads laws hf (.inl he) atBase stands record result (fun _ => same) need
  cases called : e.call with
  | none =>
    rw [chainOf_none _ _ _ called, (give prior).1] at pair
    change (p, acts) = (SPt.of e.src, e.acts) at pair
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
    have equal := Option.some.inj (state.symm.trans atBase)
    subst base
    have delivered := (give prior).2 (fun ready => ih.1 e.src s rfl fn caller stands ready record _ state)
    rw [called] at delivered
    exact delivered
  | some call =>
    obtain ⟨settled, sig, entry, _, P, _⟩ := part_placed R src accepts reads laws hf
    obtain ⟨last, rule⟩ := incoming_call P entry he (give prior).1 called
    rw [last] at pair
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
    refine ih.2 _ _ _ _ _ rule ?_ _ state
    intro v ready
    have delivered := (give v).2 (fun h => ready e.src s rfl fn caller stands h record _ atBase)
    rw [called] at delivered
    rcases delivered with forward | failed
    · exact .inl forward
    · exact .inr (.inl failed)

theorem following_return (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src))
    (hf : f ∈ (R.source src).fns)
    {a b a1 a2 : ArrivalAt (R.setting src)} {args : SValuation → Prop}
    (ih : Following R src f ex ty p prior)
    (back : SymReturn (R.symbolic src) (R.derives src) p a prior a1 args a2 q b after) :
    Following R src f ex ty q after := by
  obtain ⟨settled, sig, entry, _, P, _⟩ := part_placed R src accepts reads laws hf
  have source : ∃ pre info post, SymCode.into (R.symbolic src) q = .continuation p pre info post := by
    cases back with
    | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ into _ _ _ _ _ _ _ => exact ⟨_, _, _, into⟩
  obtain ⟨pre, info, post, into⟩ := source
  constructor
  · intro pt s eq fn caller stands finish _ st state
    subst q
    have recvs := inputs_of_finish P entry fn caller stands finish state
    rw [into] at recvs
    exact False.elim recvs
  · intro x pre' info' post' suffix rule deliver st state
    cases rule.symm.trans into
    rcases deliver prior ih.1 with forward | failed | later
    · exact (returned_value laws P.formed P.wf back state into (.inl forward)).supplies laws (P.wf _ _ state)
    · exact (returned_value laws P.formed P.wf back state into (.inr failed)).supplies laws (P.wf _ _ state)
    · exact later.supplies laws (P.wf _ _ state)

theorem following_trace (covered : StepStaysCovered) (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) (sound : DerivesSound (R.setting src) (R.derives src))
    (hf : f ∈ (R.source src).fns) (result : ((R.stateParams src).declared f.name).map (·.resultTy) = some ty)
    {strand : StrandId} {act : ActId} {ms : List (Machine SourcePt)} {a : ArrivalAt (R.setting src)}
    (trace : R.Traced src strand act ms p a prior) : Following R src f ex ty p prior := by
  obtain ⟨settled, sig, entry, _, P, _⟩ := part_placed R src accepts reads laws hf
  induction trace with
  | entry ms p sig a into _ _ _ =>
    constructor
    · intro pt s eq fn caller stands finish _ st state
      subst p
      have recvs := inputs_of_finish P entry fn caller stands finish state
      rw [into] at recvs
      exact False.elim recvs
    · intro x before info post suffix rule
      cases rule.symm.trans into
  | along ms p q a b before after _ step run ih =>
    constructor
    · intro pt s eq fn caller stands finish record T state
      subst q
      have recvs := inputs_of_finish P entry fn caller stands finish state
      obtain ⟨acts, st, next, out, at_, taken, goes⟩ := arriving_of_step step
      obtain ⟨u, v, hu, _, cov, _⟩ := covered _ _ _ _ _ _ laws sound accepts.headers P.formed run
      have same := Option.some.inj (hu.symm.trans state)
      subst u
      exact arriving_value laws P.formed P.wf recvs at_ taken goes state ⟨v, cov⟩
        (supply_input accepts reads laws hf result stands finish record ih at_)
    · intro x pre info post suffix rule
      obtain ⟨_, _, _, _, _, _, goes⟩ := arriving_of_step step
      cases goes with
      | step into | join _ _ _ _ into _ | headerEnter _ into
      | headerNext _ _ _ _ into _ _ | invariant _ _ into => cases rule.symm.trans into
  | returned ms p q a b before after a1 args a2 _ back _ ih =>
    exact following_return accepts reads laws hf ih back
  | later _ _ _ _ _ _ ih => exact ih
  | settles _ _ _ _ _ _ _ _ _ _ _ ih => exact ih

end Kernel.DescribeProof.CalleeEnds
