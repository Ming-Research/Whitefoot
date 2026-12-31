module

public import Whitefoot.DescribeProof.ClauseReads.RootsAfter
public import Whitefoot.DescribeProof.Forms.Closing
public import Whitefoot.DescribeProof.Forms.EdgeRoots
public import Whitefoot.DescribeProof.Forms.Formals
public import Whitefoot.DescribeProof.Forms.Hidden
public import Whitefoot.OwnProofs.ReleaseOwners
public import Whitefoot.OwnProofs.ReturnStep
public import Whitefoot.OwnProofs.RowAgrees

/-!
# The end of an edge is closed (part L8, #2025)

`Closes` asks at the end of an edge for what the row and its acts alone do not
give (`Going`). This file gives it at each edge that opens no object's state and
leads to a point that lists no hidden slot (`edge_closes`): every reference of
the arrival is the whole of its binding (`end_whole`), a root only acts have is
empty in the row's store (`end_empty`), and nothing refers into such a root or
into a binding the row fills for itself (`row_unreferred`).
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof DescribeProof.Formed

/-- The machine reserves the names of the roots only acts have. -/
theorem ActsOnly.percent {x : String} (only : ActsOnly x) : x.startsWith "%" = true := by
  rw [String.startsWith_string_iff]
  obtain ⟨pos, rfl | rfl | rfl⟩ := only
  · exact List.IsPrefix.trans (by decide +kernel) (binder_starts "%scrutinee" pos)
  · exact List.IsPrefix.trans (by decide +kernel) (binder_starts "%outcome" pos)
  · exact List.IsPrefix.trans (by decide +kernel) (binder_starts "%results" pos)

section Closed

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m m1 : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs out : SValuation → Prop} {e : SymEdge (R.setting src)} {t : Store}
  {events : List RowEvent} {c : Control SourcePt} {made : List (Act (R.setting src))}
  {own extra roots aside : List String} {a : ArrivalAt (R.setting src)} {w : Witness R} {permits : HostPermits}

/-- A reference the arrival holds where one of its roots stands is the whole of
that root's own binding: at a root that is no binding of the activation the
arrival holds what the machine held before the row. -/
theorem end_whole (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : RunsAt w permits src env entryStart received m)
    (kept : OthersKeep R src env m prior)
    {T : State (R.setting src)}
    (fromRow : ∀ r ∈ T.roots, referentBinding r.1 = none ∨ ∃ r' ∈ st0.roots, r'.1 = r.1)
    (places : ∀ r, a.place r = (R.reading src m prior s f).place r)
    (row : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t events c)
    {owed : List RowEvent} (left : RowLeaves m s f.readAct events t T a extra aside owed) :
    ∀ r ∈ T.roots, ∀ q, a.place r.1 = some q → ∀ held, a.store.get? q = some held →
      held.targets.isNone = false → q = .binding f.readAct r.1 := by
  intro r mem q at_ held there refers
  rw [places] at at_
  rcases fromRow r mem with own | ⟨r', mem', eq⟩
  · rw [reading_place own] at at_
    exact (Option.some.inj at_).symm
  rw [← eq] at at_ ⊢
  by_cases own : ∃ x, q.root = .binding f.readAct x
  · exact kept.placed s f h.ready st0 h.state r' mem' q at_ (.inl own)
  have root := reference_whole there refers
  rw [← left.beside.root q.root fun x _ eq => own ⟨x, eq⟩] at root
  have root := emptied_reference refers _ root
  obtain ⟨ts, targets⟩ : ∃ ts, held.targets = some ts := by
    cases found : held.targets with
    | none =>
      rw [found] at refers
      cases refers
    | some ts => exact ⟨ts, rfl⟩
  obtain ⟨running, strand', found, _, owes, mode, callers, frames⟩ := h.ready
  obtain rfl := Option.some.inj (h.at_.symm.trans found)
  rcases CallScope.row_reference (R := (w.realized src env entryStart received).run)
      premises.source
      (Realized.run_running.mpr ⟨premises.reaches, running, h.at_, owes, mode, callers, frames⟩) row root targets with before | ⟨⟨y, name⟩, _⟩
  · refine kept.placed s f h.ready st0 h.state r' mem' q at_ (.inr ⟨held, ?_, refers⟩)
    have same : a.store.root? q.root = m.store.root? q.root := (reference_whole there refers).trans before.symm
    unfold Store.get? at there ⊢
    rw [← same]
    exact there
  · exact absurd ⟨y, by rw [name, h.own]⟩ own

/-- Nor has the machine anything there when an activation arrives. -/
theorem arrival_empty (premises : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (reach : Reaches (R.started src entryStart received) env (Machine.start (R.started src entryStart received)) m)
    {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f) {x : String} (only : ActsOnly x) :
    m.store.root? (.binding f.act x) = none := by
  obtain ⟨live, strand, found, _, _, _, callers, frames⟩ := ready
  exact noPercentHeld (R := (w.realized src env entryStart received).run)
    (rowEventsAgree_of_shared rowEventsAgreeShared fun _ _ _ _ _ R => allAgree_of_agreeing returnAgrees R)
    (fun m' reach' => (allAgree_of_agreeing returnAgrees _ m' reach').agree)
    (premises.runsAt free reach).source live (List.mem_of_find?_eq_some found)
    (by rw [frames]; exact List.mem_cons_self) only.percent

/-- The row's store has nothing at a root only acts have. -/
theorem end_empty (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : RunsAt w permits src env entryStart received m)
    (row : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t events c)
    (owed : List RowEvent) {x : String} (only : ActsOnly x) :
    (rowStore t owed).root? (.binding f.readAct x) = none := by
  have start := only.percent
  obtain ⟨running, strand', found, _, owes, mode, callers, frames⟩ := h.ready
  obtain rfl := Option.some.inj (h.at_.symm.trans found)
  have run : RunningFrame (R.started src entryStart received) env m s strand f :=
      ⟨premises.reaches, running, h.at_, owes, mode, callers, frames⟩
  have runningRow : (w.realized src env entryStart received).run.Running m s strand f :=
    Realized.run_running.mpr run
  obtain ⟨_, _, node, _⟩ := realizes_at premises.source.1 runningRow
  have none_ := (noPercent (R := (w.realized src env entryStart received).run)
    (rowEventsAgree_of_shared rowEventsAgreeShared fun _ _ _ _ _ R => allAgree_of_agreeing returnAgrees R)
    (fun m' reach' => (allAgree_of_agreeing returnAgrees _ m' reach').agree)
    premises.source runningRow node row start).2
  rw [h.own]
  rcases DescribeProof.RootsLive.emptied_or (.binding f.act x) ((RowEvent.accesses owed).map (·.place)) t with
    empty | alike
  · exact empty
  · rw [none_] at alike
    exact alike.empty

/-- Close an edge that opens no object state, given the comparison
for the slots the next row reads. -/
theorem edge_closes_with_slots (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : RunsAt w permits src env entryStart received m) (plain : m.Plain)
    (kept : OthersKeep R src env m prior) (writes : WritesTake R src env entryStart m prior)
    (row : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t events c)
    (edge_ : e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point) (noCall : e.call = none)
    (noExit : e.exit = none) (away : prodAt fn.body f.point.pos = some "atomic_stmt" → f.point.phase ≠ 0)
    (slots : EdgeSlots R src s f st0 out e made a m1)
    (going : Going R src m prior s f st0 inputs strand.reach e t events c made own extra roots aside a out) :
    Closes R src m s f st0 out e t events made own extra roots aside a m1
      (leftOwed strand.reach (st0.applyAll e.acts) f.readAct c) := by
  have accepts := premises.accepts
  have reads := premises.reads
  have laws := premises.laws
  have code := acceptedCodeFormed R src accepts reads
  have early : ∀ root, .leave root ∈ made → ∀ pos, root ∉ rootsBefore fn pos :=
    fun root mem pos => going.early root mem fn h.fn_ pos
  obtain ⟨order, ordered, perm⟩ := going.acts
  have shut : Opening.Closed made := made_closed edge_ away ordered
  have on := edge_on h accepts reads edge_ noCall noExit ordered early
  have formed : st0.actsFormed made = true := by
    obtain ⟨after, mem⟩ := on
    have all := h.formed _ mem
    rw [actsFormed_append, Bool.and_eq_true] at all
    exact all.1
  have logged := row_logged premises h.ready h.at_ row
  have quiet := owed_unbound strand.reach (st0.applyAll e.acts) f.readAct c
  have hidden : ∀ {x}, ¬ OpenName x → Unreferred (m.afterRow s t events).trace (.binding f.readAct x) :=
    fun no => row_unreferred premises.static plain row no
  have fromRow := closed_roots laws shut h.wellFormed formed
  refine {
    places := end_places h kept fromRow going.places
    rooted := fun x mem none_ => ?_
    empty := fun x there mem => (going.extras x mem).elim (end_empty h premises row _) fun no => absurd there no.1
    away := fun p held there _ q sel x mem => ?_
    whole := end_whole h premises kept fromRow going.places row going.left
    logged := logged
    extras := fun x mem => (going.extras x mem).elim
      (fun only => (owed_unreferred quiet (hidden only.reserved)).unselected)
      fun spent => owed_unselected (ExitHistory.recording premises.source) quiet spent.2
    formal := fun x mem => ((states_referents laws code (accepted_wellFormed R src accepts reads laws) _ _ h.state).acts
      laws (StateProof.Extend.wellFormed_iff.1 h.wellFormed) formed).own (going.bound x mem)
    follows := along_follows laws writes h.ready h.wellFormed h.formed h.follows going.along on
      (fun act mem => closed_no_effect (shut act mem)) (fun act mem cross => ?_)
      going.leaves
    next := edge_next h accepts reads laws code edge_ noCall noExit ordered early
    slots := slots
    gives := quiet_starts h.at_ row going.leads _ }
  · rcases List.mem_append.1 mem with mem | mem
    · rcases going.hidden x mem with ⟨no, _⟩ | ⟨⟨y, hy, eq⟩, _⟩
      · exact owed_unreferred quiet (hidden no)
      · rw [ordered] at hy
        exact absurd eq (none_ y (left_roots hy).1)
    · obtain ⟨ver, there⟩ := edge_present h accepts reads laws code edge_ noCall noExit ordered early x
        (perm.mem_iff.2 (List.mem_append_right extra mem))
      exact absurd rfl (none_ (x, ver) there)
  · have no : ¬ OpenName x := by
      rcases going.left.apart x mem with ⟨only, _⟩ | ⟨no, _⟩
      · exact only.reserved
      · exact no
    exact away_unreferred logged (hidden no) there q sel
  · have own := shut act mem
    cases act <;> first
      | exact ⟨_, rfl⟩
      | (cases cross; done)
      | (cases own; done)

/-- What `Closes` asks holds at an edge the row went on by, where no hidden slot
is listed at the point it leads to. -/
theorem edge_closes (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : RunsAt w permits src env entryStart received m) (plain : m.Plain)
    (kept : OthersKeep R src env m prior) (writes : WritesTake R src env entryStart m prior)
    (row : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t events c)
    (edge_ : e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point) (noCall : e.call = none)
    (noExit : e.exit = none) (away : prodAt fn.body f.point.pos = some "atomic_stmt" → f.point.phase ≠ 0)
    (slots : hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src) (Code.rowAt (R.code src) e.dst f.act) e.dst
      f.act = [])
    (going : Going R src m prior s f st0 inputs strand.reach e t events c made own extra roots aside a out) :
    Closes R src m s f st0 out e t events made own extra roots aside a m1
      (leftOwed strand.reach (st0.applyAll e.acts) f.readAct c) := by
  refine edge_closes_with_slots h premises plain kept writes row edge_ noCall noExit away ?_ going
  intro _ _ _ _ _
  rw [h.own, slots]
  rfl

end Closed

end FormsProof

end Kernel
