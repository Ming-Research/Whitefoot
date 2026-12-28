import Whitefoot.DescribeProof.Forms.Closed
import Whitefoot.DescribeProof.Forms.RootsApart

/-!
# The plain group takes the acts of its edges (part L8, #2025)

A row of the plain group that goes on took an edge of its point (`plain_takes`),
which leads to a point that lists no hidden slot (`plain_landed`), so the step
that executed it took the edge's acts (`went_taken`, `edge_closes`). None of its
rows ends the activation, and one that stops for an operation's domain reached a
site. So `PlainFormsReachEdges` holds (`plainFormsReachEdges`).
-/

namespace Kernel

namespace FormsProof

open DescribeProof DescribeProof.Formed

section Group

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId}
  {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree} {st0 : State (R.setting src)}
  {inputs : SValuation → Prop}

/-- An edge of a point of the plain group goes to a point of the function, where
none of the statement's slots is listed. -/
theorem plain_landed (h : Here R src m prior s f strand fn s0 st0 inputs) (reads : R.Reads src)
    (group : pointGroup (R.params src) (R.stateParams src) (R.source src) f.point = .plain)
    {e : SymEdge (R.setting src)} (edge_ : e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point) :
    e.dst.caller = none ∧ hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
      (Code.rowAt (R.code src) e.dst f.act) e.dst f.act = [] := by
  obtain ⟨pi, rd, fuel, written, read⟩ := plain_row (sp := R.stateParams src) h.caller h.fn_ h.stands group
  rw [read.edges] at edge_
  have plain := read.group.trans group
  rw [h.named] at plain
  have landed := plain_lands h.stands (fun first => by
    rw [(read.whole first).1]
    exact grown_at reads h.mem h.stands) plain e edge_
  refine ⟨landed.2.1, plain_slots reads h.mem h.fn_ h.stands (fun first => ?_) landed f.act⟩
  obtain ⟨ret, _, passed⟩ := first_plain h.caller h.fn_ h.stands group first
  exact ⟨ret, passed, (first_unlisted h.fn_ h.stands group first).2⟩

end Group

end FormsProof

open DescribeProof FormsProof

/-- `PlainFormsReachEdges` holds. -/
theorem plainFormsReachEdges : PlainFormsReachEdges := by
  intro covered formed typed ways references referents knownRefs alike keys writes expressions others R w permits
    src env entryStart received premises free m prior so
  have expressions := expressions covered formed typed ways references referents knownRefs alike keys writes others R w permits
    src env entryStart received premises free m prior so
  have writes := writes R w permits src env entryStart received premises free m prior so
  have others := others covered formed R w permits src env entryStart received premises free m prior so
  have reach := newest_reached so.execution
  have runs := premises.runsAt free reach
  have tries := premises.tries free
  have plain := machine_plain premises.static
    (fun u source before step => premises.contexts.places u m source before (free u before) step) reach
  have recording := ExitHistory.recording runs.source
  have takes : R.Described src env entryStart (m :: prior) → ∀ s f, Ready m s f → R.InSource src f.point → R.rowGroup src f.point = .plain →
      ∀ strand, m.strand? s = some strand → ∃ fn s0 st0 inputs, Here R src m prior s f strand fn s0 st0 inputs ∧
        (Prepares f.point (Code.rowAt (R.code src) f.point f.act) ∨ Does strand.reach
          (Went R src m prior s f st0 inputs strand.reach
            (symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point))
          (R.SiteReached src) (Code.rowAt (R.code src) f.point f.act) m.store []) := by
    intro described s f ready inSource group strand at_
    obtain ⟨strand', fn, s0, st0, inputs, h⟩ := here_of runs covered described ready inSource
    obtain rfl := Option.some.inj (at_.symm.trans h.at_)
    refine ⟨fn, s0, st0, inputs, h, ?_⟩
    rcases h.shape with source | ⟨_, prep⟩ | ⟨header, _⟩
    · exact .inr (plain_takes h premises.static
        (binding_rows runs tries ready at_ h.reach_plain) expressions writes source group (fun _ => spare_of premises.static plain)
        (slots_apart h premises.accepts premises.reads premises.laws))
    · exact .inl prep
    · obtain ⟨_, _, _, _, read⟩ := plain_row (sp := R.stateParams src) h.caller h.fn_ h.stands group
      have phases := plain_phase (read.group.trans group)
      unfold leavePhase at phases
      omega
  exact {
    goes := fun described s f ready inSource group _ m1 st1 g step _ found on _ strand store events c at_ row => by
      obtain ⟨fn, s0, st0, inputs, h, does⟩ := takes described s f ready inSource group strand at_
      rcases does with prep | does
      · obtain ⟨_, rfl⟩ := (prep _ _).1 _ _ _ row
        cases h.ordinary (Others.plainReady (premises.runsAt free (reach.tail (s := .strand s) (by
          exact (stepBy_started (R.started src entryStart received) env m s).trans step))))
          ((stepBy_started (R.started src entryStart received) env m s).trans step) row
      obtain ⟨e, edge_, noCall, noExit, noState, made, own, extra, roots, aside, a, out, going⟩ := does.1 _ _ _ row
      obtain ⟨caller, slots⟩ := plain_landed h premises.reads group edge_
      have away : Formed.prodAt fn.body f.point.pos = some "atomic_stmt" → f.point.phase ≠ 0 := fun kind first => by
        have is : Formed.prodAt fn.body f.point.pos = some s0.stmt.prod := by simp [Formed.prodAt, h.stands]
        exact (first_plain h.caller h.fn_ h.stands group first).2.1 (Option.some.inj (is.symm.trans kind))
      have took := went_taken premises.validity recording h.ready h.at_ h.reach_plain h.own row
        ((stepBy_started (R.started src entryStart received) env m s).trans step) h.fn_ edge_ noCall noExit
        noState h.started going
        (edge_closes h runs plain others writes row edge_ noCall noExit away slots going)
        (((SourcePt.reading_plain caller).1 _).trans h.own.symm) found on
      cases c <;> exact took
    ends := fun described s f st ready inSource group at_ _ _ store events rs row => by
      obtain ⟨_, _, _, _, _, does⟩ := takes described s f ready inSource group st at_
      rcases does with prep | does
      · obtain ⟨_, eq⟩ := (prep _ _).1 _ _ _ row
        cases eq
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, going⟩ := does.1 _ _ _ row
      rcases going.leads with ⟨eq | eq, _⟩ | ⟨_, eq⟩ <;> cases eq
    stops := fun described s f st why ready inSource group at_ row owner => by
      obtain ⟨_, _, _, _, _, does⟩ := takes described s f ready inSource group st at_
      rcases does with prep | does
      · exact ((prep _ _).2 why row owner).elim
      · exact does.2 why row owner
    enters := fun is => by cases is
    guards := fun is => by cases is }

end Kernel
