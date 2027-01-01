module

public import Whitefoot.OperandAtLaunch

/-!
# The operand of a member that runs in order, at its launch (PAR-1, PAR-4)

Where the implementation leaves a site in order, `statementReading` takes the
values of a member from the execution itself. So each entry that the operand of
the member's statement reads through has the values the row reads, and covers the
place read (`operand_ordered`).
-/

@[expose] public section


namespace Kernel.PlaceWalk

variable {c : Started SiteCode} {env : Env} {m₀ u : Machine SourcePt} {f g : Frame SourcePt} {y s : StrandId}

/-- The row a member's strand runs next is that of its running frame. -/
theorem row_top {q : SourcePt} (row : u.ownRow? y s = some q) :
    ∃ g, rowFrame? u (.strand s) = some g ∧ g.point = q := by
  unfold Machine.ownRow? at row
  obtain ⟨g, top, rest⟩ := Option.bind_eq_some_iff.mp row
  split at rest
  · exact ⟨g, top, Option.some.inj rest⟩
  · cases rest

/-- **The operand of a member that runs in order is told at its launch.** -/
theorem operand_ordered {history : Machine SourcePt → Ledger} {x : MemberCtx} {q : SourcePt} {st : Strand SourcePt}
    {t : Tree} {ks : List Tree} {now : String → Option TargetPlace} {ownB : Root → Prop} {events : List RowEvent}
    {i : Nat} (run : Reaches c env m₀ u)
    (left : env.overlap f.origin (m₀.counts f.origin).sites = false)
    (member : (y, ({ origin := f.origin, site := (m₀.counts f.origin).sites, index := i, taken := false } : MemberKey)) ∈
      u.members)
    (row : u.ownRow? y s = some q) (top : rowFrame? u (.strand s) = some g)
    (fn : q.fn = x.f.name) (first : q.phase = 0) (stmt : x.stmt? q.pos = some t)
    (ordinary : ∀ a, q.caller ≠ some (.call a))
    (viewed : ∀ a ∈ x.statementAccesses q.pos, a ∈ ((c.code.launchView f.point).member i).accesses)
    (g' : Root → Root) (renames : ∀ d, IndependentOperand.home q g.act d = d.renamed g')
    (names : ∀ b, ¬ ownB (g' (.binding g.act b)) →
      g' (.binding g.act b) = .binding (ReferenceSelection.owner f b) b)
    (external : ∀ r d, x.access q.pos .read r ∈ x.plainAccesses q.pos t →
      Reads (seenBy st u.store q g.act) x q.pos g.act now (.node "place" ks) d r →
      (x.access q.pos .read r).own = true → ownB (d.renamed g').root)
    (original : ∀ r d, x.access q.pos .read r ∈ x.plainAccesses q.pos t →
      Reads (seenBy st u.store q g.act) x q.pos g.act now (.node "place" ks) d r →
      u.standsFor (st.reached (IndependentOperand.home q g.act d)) = IndependentOperand.home q g.act d)
    (shared : ∀ r b, x.access q.pos .read r ∈ x.plainAccesses q.pos t → SiteOffset.value b q.pos ∈ r.offsets →
      st.reached (memberBinding g b) = memberBinding g b)
    (begins : ∀ target r d (S : Selected (seenBy st u.store q g.act) x.toFnReads q.pos g.act (.node "place" ks) target r d),
      x.access q.pos .read r ∈ x.plainAccesses q.pos t → ¬ ownB (d.renamed g').root →
      ∃ v, StartHeld c env history m₀ f (statementReading c env history).value
        (fun p => OrderedSaved c env history m₀ p y s u) g' S v)
    (reads : ∃ ds : List Place, RowEvent.accesses events = ds.map (IndependentOperand.readAt st q g.act) ∧
      ∀ d ∈ ds, ∃ r, x.access q.pos .read r ∈ x.plainAccesses q.pos t ∧ x.cellOf r = none ∧
        Reads (seenBy st u.store q g.act) x q.pos g.act now (.node "place" ks) d r) :
    OperandTold x (launchDenotes (statementReading c env history) m₀ f) i u ownB q.pos (RowEvent.accesses events) := by
  obtain ⟨h, at_, point⟩ := row_top row
  obtain rfl := Option.some.inj (at_.symm.trans top)
  refine operand_told_at_launch (values := (statementReading c env history).value)
    (saved := fun p => OrderedSaved c env history m₀ p y s u) stmt point ordinary viewed ?_ g' renames names external
    original shared begins reads
  intro r v _ fixed here
  exact (statement_ordered left).mpr (ordered_value (q := x.name q.pos r) run member row top fn rfl first fixed here)

#print axioms operand_ordered

end Kernel.PlaceWalk
