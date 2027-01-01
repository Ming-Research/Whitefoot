module

public import Whitefoot.DescribeProof.HeldReferences.EdgePoints
public import Whitefoot.DescribeProof.Expressions.ExchangeBefore

/-!
# The operands of an exchange at the acts of its edge [OP-11]

The transfer that contains the exchange gives the references and types before
each of its acts. A place reached through a reference has the act that made
the reference among its own acts, so the reference keeps its target at the
end of the operand even where no binding holds it.
-/

@[expose] public section


namespace Kernel.DescribeProof

open StateProof StateProof.Growing FormsProof HeldReferences _root_.Kernel.DescribeProof.Formed

section Acts
variable {σ : StateSetting}

/-- One of the acts makes the reference `x`. -/
def MakesReference (acts : List (Act σ)) (x : String) : Prop :=
  ∃ before act since, acts = before ++ act :: since ∧ act.makesReference? = some x

theorem MakesReference.after {acts : List (Act σ)} {x : String} (h : MakesReference acts x)
    (first : List (Act σ)) : MakesReference (first ++ acts) x := by
  obtain ⟨before, act, since, rfl, is⟩ := h
  exact ⟨first ++ before, act, since, (List.append_assoc _ _ _).symm, is⟩

theorem MakesReference.before {acts : List (Act σ)} {x : String} (h : MakesReference acts x)
    (last : List (Act σ)) : MakesReference (acts ++ last) x := by
  obtain ⟨before, act, since, rfl, is⟩ := h
  exact ⟨before, act, since ++ last, by simp, is⟩

/-- The acts that form a run make the reference it is reached through. -/
theorem run_makes (rd : ActReads σ) (fuel : Nat) (name : String) (run : RunBorrow) (e : Tree) :
    Gives (runActs rd name fuel run e) fun x => MakesReference x.1 name := by
  cases fuel with
  | zero => unfold runActs; exact gives_none
  | succ fuel =>
    unfold runActs
    refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
    refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
    refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
    refine gives_bind (gives_any _) fun _ _ => ?_
    refine gives_bind (gives_any _) fun _ _ => ?_
    dsimp only
    split
    · exact gives_bind (Q := fun form => MakesReference form name) (gives_some ⟨[], _, [], rfl, rfl⟩)
        fun form h => gives_some (h.after _)
    · split
      · exact gives_bind (Q := fun form => MakesReference form name) (gives_some ⟨[], _, [], rfl, rfl⟩)
          fun form h => gives_some (h.after _)
      · exact gives_bind (Q := fun form => MakesReference form name)
          (gives_map (gives_any _) fun _ _ => ⟨[_], _, [], rfl, rfl⟩) fun form h => gives_some (h.after _)
    · exact gives_bind (Q := fun form => MakesReference form name) gives_none fun form h => gives_some (h.after _)

/-- The acts of a place make the reference it is reached through. -/
theorem place_makes {rd : ActReads σ} {name : String} {fuel : Nat} {p : Tree} {acts : List (Act σ)}
    {at_ : PlaceAt} (found : placeActs rd name fuel p = some (acts, at_)) {ref : String}
    (via : at_.through = some ref) : MakesReference acts ref := by
  cases fuel with
  | zero => cases found
  | succ fuel =>
    obtain ⟨_, _, _, _, _, cases_⟩ := place_cases found
    rcases cases_ with ⟨_, _, _, direct, _⟩ | ⟨_, _, _, as, _, _, _, rfl, _, name_, _⟩ |
      ⟨_, _, _, run, as, _, bs, _, _, _, _, formed, _, rfl, _, name_, _⟩
    · rw [via] at direct
      cases direct
    · cases via.symm.trans name_
      exact ⟨[], _, as, rfl, rfl⟩
    · cases via.symm.trans name_
      exact MakesReference.before (run_makes rd fuel _ run _ _ formed) bs

end Acts

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}

/-- The point information from the induction on transfers. The read
has not yet happened. Neither its value nor its destination is an input. -/
def ReadPoints (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f, Ready m s f → ∀ (q : PlaceAt) name act, q.reading name = some act →
    ∀ acc rest st a held, InRow R src m prior s f acc (act :: rest) st a held →
    ∀ v, held v → CoversUnder (R.setting src) st a v →
      (∃ A, AliveNumbers st v a A) ∧ HeldReferences.TypedAt st v a

/-- The points of both reads, including selections reached through a call. -/
theorem readPoints_of (covered : RunsCovered) (formed : AcceptedCodeFormed)
    (ways : EveryDescribed KeepsWays) :
    EveryDescribed fun R src env start m prior =>
      ActiveCallTables R src (m :: prior) → ReadPoints R src env start m prior := by
  intro R w permits src env start received h free m prior so waits s f _ q name act _ acc rest st a held
    row v given cover
  exact edge_points covered formed ways h free so waits row.1 given cover

/-- The references and the types before the walk of the second operand. -/
theorem ExchangeSite.before_points (u : ExchangeSite R src m prior) (covered : RunsCovered)
    (formed : AcceptedCodeFormed) (ways : EveryDescribed KeepsWays)
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (waits : ActiveCallTables R src (m :: prior))
    {v : SValuation} (given : u.mid v) (cover : CoversUnder (R.setting src) (u.st.applyAll u.as) u.b v) :
    (∃ A, AliveNumbers (u.st.applyAll u.as) v u.b A) ∧ HeldReferences.TypedAt (u.st.applyAll u.as) v u.b :=
  edge_points covered formed ways h free so waits u.located.edge.on given cover

/-- The references and the types after the two reads. -/
theorem ExchangePrefix.live_points {u : ExchangeSite R src m prior} (c : ExchangePrefix u)
    (covered : RunsCovered) (formed : AcceptedCodeFormed) (ways : EveryDescribed KeepsWays)
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (waits : ActiveCallTables R src (m :: prior)) :
    (∃ A, AliveNumbers c.T c.v u.endWalk A) ∧ HeldReferences.TypedAt c.T c.v u.endWalk :=
  edge_points covered formed ways h free so waits c.edge c.before c.cv

/-- One act of the walk makes the reference the second operand is reached
through. What follows it until both values are read is an evaluation, and
takes only the bindings that the walk takes. -/
theorem ExchangePrefix.formation {u : ExchangeSite R src m prior} (c : ExchangePrefix u) :
    ∃ before act since, act.makesReference? = some c.ref ∧ ArgumentActs since ∧
      c.T = (u.st.applyAll u.as).applyAll (before ++ act :: since) ∧
      ActsTaken (R.setting src) (u.st.applyAll u.as) (before ++ act :: since) u.b u.endWalk u.mid c.out ∧
      OnEdge R src m prior u.s u.f ((before ++ act :: since) ++ [u.c, u.d, .lit u.name .unit u.ty])
        (u.st.applyAll u.as) u.b u.mid ∧
      ∀ g, PassedLive.Spared g u.endWalk u.bs → PassedLive.Spared g u.endWalk since := by
  obtain ⟨before, act, since, split, makes⟩ := place_makes u.secondActs c.via
  have args : ArgumentActs u.bs := (argument_walks u.rd u.fuel).place _ _ _ u.secondActs
  have pair : u.bs ++ [u.i, u.j] = before ++ act :: (since ++ [u.i, u.j]) := by rw [split]; simp
  have readI : argumentAct u.i = true := reading_argument _ _ _ u.ri
  have readJ : argumentAct u.j = true := reading_argument _ _ _ u.rj
  refine ⟨before, act, since ++ [u.i, u.j], makes, ?_, ?_, ?_, ?_, ?_⟩
  · exact argument_append
      (fun x mem => args x (by rw [split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ mem)))
      (argument_cons readI (argument_one readJ))
  · rw [c.read, c.state, ← pair, State.applyAll_append]
    rfl
  · rw [← pair]
    exact u.located.second.append (by rw [← c.state]; exact c.reads)
  · rw [← pair, List.append_assoc]
    exact u.located.edge.on
  intro g spare root ver p mem at_
  rcases List.mem_append.1 mem with mem | mem
  · exact spare root ver p (by rw [split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ mem)) at_
  · have reads : ∀ x ∈ [u.i, u.j], ∀ r k, x ≠ Act.write r [] .consumed k := by
      intro x hx r k eq
      subst eq
      have shape : ∀ (q : PlaceAt) n, q.reading n ≠ some (Act.write (σ := R.setting src) r [] .consumed k) := by
        intro q n made
        unfold PlaceAt.reading at made
        split at made
        · cases made
        · obtain ⟨_, _, bad⟩ := Option.map_eq_some_iff.1 made
          cases bad
      rcases List.mem_cons.1 hx with eq | hx
      · exact shape _ _ (u.ri.trans (congrArg some eq.symm))
      · exact shape _ _ (u.rj.trans (congrArg some (List.mem_singleton.1 hx).symm))
    exact (reads _ mem root ver rfl).elim

/-- The reference the second operand is reached through keeps its target
until both values are read. The bindings its subscripts take must not be
ones the reference depends on. -/
theorem ExchangePrefix.tracked_points {u : ExchangeSite R src m prior} (c : ExchangePrefix u)
    (covered : RunsCovered) (formed : AcceptedCodeFormed) (ways : EveryDescribed KeepsWays)
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (waits : ActiveCallTables R src (m :: prior))
    (spare : ∀ g, contentIn (evalAll (R.setting src) c.v c.T) (c.T.canon c.ref) = some g →
      PassedLive.Spared g u.endWalk u.bs) :
    ∃ A, AliveNumbers c.T c.v u.endWalk A ∧ TracksEither c.T c.v u.endWalk.store A (c.T.canon c.ref) := by
  obtain ⟨⟨_, _, place⟩, _⟩ := (c.named c.v c.before c.cv).2.2 c.ref c.via
  obtain ⟨g, _, _, content, _⟩ := HeldReferences.through_parts place
  obtain ⟨before, act, since, makes, rest, state, taken, edge, moves⟩ := c.formation
  have result := edge_tracked covered formed ways h free so waits edge makes rest taken c.before
    (by rw [← state]; exact c.cv) (g := g) (by rw [← state]; exact content) (moves g (spare g content))
  rw [← state] at result
  exact result

#print axioms readPoints_of
#print axioms ExchangePrefix.tracked_points

end Kernel.DescribeProof
