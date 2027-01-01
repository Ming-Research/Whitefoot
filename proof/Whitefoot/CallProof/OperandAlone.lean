module

public import Whitefoot.CallProof.ChosenVisit
public import Whitefoot.OperandAtLaunch

/-!
# The operand of a member that runs alone, at the chosen launch (PAR-1, PAR-4)

A member that runs alone stands at the statement whose operand it evaluates
(`stands_at_row`), and its run has a twin from the launch that `denotesAt`
chooses. So each entry the operand reads through has the member's values there,
and covers the place read (`operand_alone`).
-/

@[expose] public section


namespace Kernel.CallProof.AloneAtLaunch

open SoloAgreement PlaceWalk

variable {c : Started SiteCode} {env : Env} {m₀ start q₀ n : Machine SourcePt} {f g : Frame SourcePt}
  {y : StrandId} {k : MemberKey}

/-- A strand in the member's own statements whose row is a statement's first
stands at that statement. -/
theorem stands_at_row (own : ownStatements y n = true) (top : rowFrame? n (.strand y) = some g) {fn : String}
    {here : SPos} (at_fn : g.point.fn = fn) (at_pos : g.point.pos = here) (first : g.point.phase = 0) :
    standsAt y fn here n = true := by
  unfold standsAt
  rw [top, Option.any_some, at_fn, at_pos, first]
  simpa [ownStatements] using own

/-- What the twin of the run keeps of an offset fixed when the member formed a
reference. -/
def TwinSaved (c : Started SiteCode) (env : Env) (history : Machine SourcePt → Ledger) (m₀ : Machine SourcePt)
    (f : Frame SourcePt) (y : StrandId) (start q₀ n : Machine SourcePt) (q : SitePlace) (i : Nat) (o : SiteOffset)
    (v : Nat) : Prop :=
  ∀ n', Agree (fun act => ¬ Same act start q₀) y n n' → VisitSaved c env history m₀ f q y q₀ y n' i o v

/-- **The operand of a member that runs alone is told at the chosen launch.**
The premises after `ran` are of the references and the places read, each at the
machine `n` that the member reached or at the launch. -/
theorem operand_alone {history : Machine SourcePt → Ledger} {x : MemberCtx} {q : SourcePt} {st : Strand SourcePt}
    {t : Tree} {ks : List Tree} {now : String → Option TargetPlace} {ownB : Root → Prop} {events : List RowEvent}
    (T : Twins c env m₀ f y k start q₀) (run : StepsAlone c env.solo y (fun _ => True) start n)
    (own : ownStatements y n = true) (top : rowFrame? n (.strand y) = some g) (at_ : g.point = q)
    (fn : q.fn = x.f.name) (first : q.phase = 0) (stmt : x.stmt? q.pos = some t)
    (ordinary : ∀ a, q.caller ≠ some (.call a))
    (viewed : ∀ u ∈ x.statementAccesses q.pos, u ∈ ((c.code.launchView f.point).member k.index).accesses)
    (kept : ∀ r b, x.access q.pos .read r ∈ x.plainAccesses q.pos t → SiteOffset.value b q.pos ∈ r.offsets →
      ∀ act name, (memberBinding g b).root = .binding act name → Same act start q₀)
    (g' : Root → Root) (renames : ∀ d, IndependentOperand.home q g.act d = d.renamed g')
    (names : ∀ b, ¬ ownB (g' (.binding g.act b)) →
      g' (.binding g.act b) = .binding (ReferenceSelection.owner f b) b)
    (external : ∀ r d, x.access q.pos .read r ∈ x.plainAccesses q.pos t →
      Reads (seenBy st n.store q g.act) x q.pos g.act now (.node "place" ks) d r →
      (x.access q.pos .read r).own = true → ownB (d.renamed g').root)
    (original : ∀ r d, x.access q.pos .read r ∈ x.plainAccesses q.pos t →
      Reads (seenBy st n.store q g.act) x q.pos g.act now (.node "place" ks) d r →
      n.standsFor (st.reached (IndependentOperand.home q g.act d)) = IndependentOperand.home q g.act d)
    (shared : ∀ r b, x.access q.pos .read r ∈ x.plainAccesses q.pos t → SiteOffset.value b q.pos ∈ r.offsets →
      st.reached (memberBinding g b) = memberBinding g b)
    (begins : ∀ target r d (S : Selected (seenBy st n.store q g.act) x.toFnReads q.pos g.act (.node "place" ks) target r d),
      x.access q.pos .read r ∈ x.plainAccesses q.pos t → ¬ ownB (d.renamed g').root →
      ∃ v, StartHeld c env history m₀ f (fun m f k q v => SiteValue c env m f k q v history)
        (TwinSaved c env history m₀ f y start q₀ n) g' S v)
    (reads : ∃ ds : List Place, RowEvent.accesses events = ds.map (IndependentOperand.readAt st q g.act) ∧
      ∀ d ∈ ds, ∃ r, x.access q.pos .read r ∈ x.plainAccesses q.pos t ∧ x.cellOf r = none ∧
        Reads (seenBy st n.store q g.act) x q.pos g.act now (.node "place" ks) d r) :
    OperandTold x (launchDenotes (siteReading c env history) m₀ f) k.index n ownB q.pos (RowEvent.accesses events) := by
  subst at_
  have stands := stands_at_row own top fn rfl first
  refine operand_told_at_launch (values := fun m f k q v => SiteValue c env m f k q v history)
    (saved := TwinSaved c env history m₀ f y start q₀ n) stmt rfl ordinary viewed ?_ g' renames names external original
    shared begins reads
  intro r v listed fixed here
  refine alone_value (q := x.name g.point.pos r) T run stands top fixed ?_ ?_
  · intro n' A i o hit near
    exact (here i o hit near).imp id fun saved => saved n' A
  · intro i b hit
    exact kept r b listed (List.mem_of_getElem? hit)

#print axioms operand_alone

end Kernel.CallProof.AloneAtLaunch
