module

public import Whitefoot.DescribeProof.Forms.ObjectEdge
public import Whitefoot.DescribeProof.Forms.Closed
public import Whitefoot.DescribeProof.Forms.Returning.Direct
public import Whitefoot.DescribeProof.Forms.Returning.Successor

/-!
# What a statement held leaves with its second row (part L8, #2124)

The edges of a statement's second row are those of its first over the held
values, and then let the bindings that held these leave. A row that takes an
edge without these leavings takes the point's with them (`going_held`,
`went_held`), and one that ends the activation ends it so (`ends_held`), where
no valid reference goes into one of these bindings after the row.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof StateProof

/-! ## The last bindings leave -/

section Leaves

variable {σ : StateSetting}

/-- Bindings no valid reference goes into leave a state after a row. The last
arrival counts as valid what the trace does wherever the first one did. -/
theorem leaves_end {hist : Array Event → σ.History} (reads : ReadsTrace σ hist) {act : ActId} {t : History} :
    ∀ (gone : List String) {S : State σ} {a : ArrivalAt σ} {prior : SValuation → Prop},
      Reader.validAt S act t [] a = true → RefsLast S act t a →
      (∀ x ∈ gone, a.place x = some (.binding act x) ∧ Unselected t (.binding act x)) →
      ∃ h out, ActsTaken σ S (gone.map Act.leave) a { a with history := h } prior out ∧
        ∀ b, σ.refValid a.history b = refValid t b → σ.refValid h b = refValid t b
  | [], _, a, prior, _, _, _ => ⟨a.history, prior, .nil _ _ _, fun _ same => same⟩
  | x :: gone, S, a, prior, valid, refs, each => by
    obtain ⟨place, spent⟩ := each x List.mem_cons_self
    obtain ⟨h, left, valid', refs', says⟩ := leave_step_by reads valid refs place (.inr spent.own)
    have one : ActsTaken σ S [.leave x] a { a with history := h } prior
        (FromAct S (.leave x) a { a with history := h } prior) :=
      taken_here fun v _ _ => ⟨rfl, ⟨(fun n mem new => by
        have known : S.has n.name = true := has_of_mem (show n ∈ S.nodes from mem)
        rw [known] at new
        cases new), left⟩⟩
    obtain ⟨h', out, rest, same⟩ := leaves_end reads gone
      (prior := FromAct S (.leave x) a { a with history := h } prior) valid' refs'
      fun y mem => each y (List.mem_cons_of_mem _ mem)
    refine ⟨h', out, one.append rest, fun b _ => same b ?_⟩
    exact (says b).trans (valid_scope_apart (rs := []) (fun _ mem => nomatch mem) fun mem => nomatch mem)

theorem held_leaves (gone : List String) : DescribeProof.Formed.AllLeave (gone.map (Act.leave (σ := σ))) := by
  intro x mem
  obtain ⟨root, _, rfl⟩ := List.mem_map.1 mem
  exact ⟨root, rfl⟩

end Leaves

section Second

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs out : SValuation → Prop} {e e' : SymEdge (R.setting src)}
  {t : Store} {events : List RowEvent} {c : Control SourcePt} {made : List (Act (R.setting src))}
  {own extra roots aside gone : List String} {a : ArrivalAt (R.setting src)} {r : StrandReach}

/-- **A row that took an edge took the one that then lets the bindings `gone`
leave.** The point has the second edge, and no valid reference goes into one of
the bindings after the row. -/
theorem going_held (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env start received)
    (going : Going R src m prior s f st0 inputs r e t events c made own extra roots aside a out)
    (edge_ : e' ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point) (noCall : e'.call = none)
    (noExit : e'.exit = none) (acts : e'.acts = e.acts ++ gone.map Act.leave) (dst : e'.dst = e.dst)
    (bound : ∀ x ∈ gone, referentBinding x = none) (plain : ∀ x ∈ gone, ¬ ActsOnly x)
    (spent : ∀ x ∈ gone, Unselected (m.afterRow s t events).trace (.binding f.readAct x)) :
    Going R src m prior s f st0 inputs r e' t events c made own (extra ++ gone) roots aside a out := by
  obtain ⟨order, ordered, perm⟩ := going.acts
  have whole : e'.acts = made ++ (order ++ gone).map Act.leave := by
    rw [acts, ordered, List.map_append, List.append_assoc]
  have code := acceptedCodeFormed R src premises.accepts premises.reads
  have early : ∀ root, .leave root ∈ made → ∀ pos, root ∉ rootsBefore fn pos :=
    fun root mem pos => going.early root mem fn h.fn_ pos
  have present : ∀ x ∈ gone, ∃ ver, (x, ver) ∈ (st0.applyAll made).roots := fun x mem =>
    edge_present h premises.accepts premises.reads premises.laws code edge_ noCall noExit whole early x
      (List.mem_append_right order mem)
  obtain ⟨T, state, fewer⟩ := edge_next h premises.accepts premises.reads premises.laws code edge_ noCall noExit whole early
  have off : ∀ x ∈ gone, x ∉ aside := by
    intro x mem there
    rcases going.left.apart x there with ⟨only, _⟩ | ⟨_, none_⟩
    · exact plain x mem only
    · obtain ⟨ver, root⟩ := present x mem
      exact none_ (x, ver) root rfl
  -- A binding the row ends is a root after the one edge where it is after the other.
  have back : ∀ y ∈ (st0.applyAll e'.acts).roots, y ∈ (st0.applyAll e.acts).roots := by
    intro y mem
    rw [acts] at mem
    exact (left_roots mem).1
  have still : ∀ x ∈ own ++ roots, (∃ y ∈ (st0.applyAll e.acts).roots, y.1 = x) →
      ∃ y ∈ (st0.applyAll e'.acts).roots, y.1 = x := by
    rintro x mem ⟨y, hy, eq⟩
    rw [ordered] at hy
    obtain ⟨before, no⟩ := left_roots hy
    rcases List.mem_append.1 mem with mem | mem
    · rcases going.hidden x mem with ⟨_, none_⟩ | ⟨_, there⟩
      · exact absurd eq (none_ y before)
      · obtain ⟨ver, found⟩ := Option.isSome_iff_exists.1 (there T (by rw [← dst]; exact state))
        exact fewer (x, ver) (StateProof.mem_of_lookup _ found)
    · exact absurd (perm.mem_iff.2 (List.mem_append_right extra (eq ▸ mem))) no
  have owes : leftOwed r (st0.applyAll e'.acts) f.readAct c = leftOwed r (st0.applyAll e.acts) f.readAct c := by
    rcases going.leads with ⟨rfl | rfl, _⟩ | ⟨rel, rfl⟩
    · rfl
    · rfl
    · show owedConsumes r (endedIn _ _ _) rel = owedConsumes r (endedIn _ _ _) rel
      congr 1
      unfold endedIn
      refine List.filter_congr fun z mem => ?_
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 mem
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      simp only [bne_iff_ne, ne_eq]
      constructor
      · intro no y hy eq
        obtain ⟨z, hz, same⟩ := still n hn ⟨y, hy, (Root.binding.inj eq).2.symm⟩
        exact no z hz (by rw [same])
      · exact fun no y hy eq => no y (back y hy) eq
  exact {
    acts := ⟨order ++ gone, whole, by
      refine (perm.append_right gone).trans ?_
      rw [List.append_assoc, List.append_assoc]
      exact List.perm_append_comm.append_left extra⟩
    early := going.early
    leaves := going.leaves
    bound := fun x mem => by
      rcases List.mem_append.1 mem with mem | mem
      · rcases List.mem_append.1 mem with mem | mem
        · exact going.bound x (List.mem_append_left _ mem)
        · exact bound x mem
      · exact going.bound x (List.mem_append_right _ mem)
    extras := fun x mem => (List.mem_append.1 mem).elim (going.extras x) fun mem => .inr ⟨off x mem, spent x mem⟩
    leads := by
      rw [dst]
      exact going.leads
    hidden := fun x mem => (going.hidden x mem).imp id fun ⟨has, there⟩ =>
      ⟨still x (List.mem_append_left _ mem) has, by rw [dst]; exact there⟩
    along := going.along
    places := going.places
    left := by
      rw [owes]
      exact ⟨going.left.valid, going.left.beside,
        fun x mem => (going.left.apart x mem).imp (fun ⟨only, there⟩ => ⟨only, List.mem_append_left _ there⟩) id,
        fun x there mem held at_ => (List.mem_append.1 mem).elim (fun mem => going.left.owned x there mem held at_)
          fun mem => absurd there (off x mem)⟩ }

/-- The same with the slots the next row reads, for a row that took one of the
edges `es`, each of which the point has with these leavings. -/
theorem went_held (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env start received) {es : List (SymEdge (R.setting src))}
    (went : WentWithSlots R src m prior s f st0 inputs r es t events c)
    (image : ∀ e ∈ es, e.call = none → ∃ e' ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point,
      e'.call = none ∧ e'.exit = e.exit ∧ e'.acts = e.acts ++ gone.map Act.leave ∧ e'.dst = e.dst)
    (bound : ∀ x ∈ gone, referentBinding x = none) (plain : ∀ x ∈ gone, ¬ ActsOnly x)
    (spent : ∀ x ∈ gone, Unselected (m.afterRow s t events).trace (.binding f.readAct x)) :
    WentWithSlots R src m prior s f st0 inputs r
      (symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point) t events c := by
  obtain ⟨e, mem, call, exit, opens, caller, made, own, extra, roots, aside, a, out, going, slots⟩ := went
  obtain ⟨e', mem', call', exit', acts, dst⟩ := image e mem call
  rw [exit] at exit'
  refine ⟨e', mem', call', exit', ?_, by rw [dst]; exact caller, made, own, extra ++ gone, roots, aside, a, out,
    going_held h premises going mem' call' exit' acts dst bound plain spent, fun v holds covers => ?_⟩
  · unfold SymEdge.opens at opens ⊢
    rw [acts, List.filterMap_append, opens, List.nil_append, List.filterMap_eq_nil_iff]
    intro x there
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 there
    rfl
  · rw [dst, acts, State.applyAll_append]
    exact (slots_leave (held_leaves gone) _ v _ _ _).trans (slots v holds covers)

/-- **A row that returns on an edge the point has with these leavings ends the
activation as the symbolic code does.** -/
theorem ends_held (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (others : OthersKeep R src env m prior)
    (away : DescribeProof.Formed.prodAt fn.body f.point.pos = some "atomic_stmt" → f.point.phase ≠ 0)
    {es : List (SymEdge (R.setting src))}
    (image : ∀ e ∈ es, e.call = none → ∃ e' ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point,
      e'.call = none ∧ e'.exit = e.exit ∧ e'.acts = e.acts ++ gone.map Act.leave ∧ e'.dst = e.dst)
    (bound : ∀ x ∈ gone, referentBinding x = none)
    (spent : ∀ t acc rs, execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t acc (.ret rs) →
      ∀ x ∈ gone, Unselected (m.afterRow s t acc).trace (.binding f.readAct x)) :
    EndsBy R src m prior s f st0 inputs strand es := by
  intro e mem x exit noCall a prior_ aside t acc rs along formed made left outer entries value ran
  obtain ⟨e', mem', call', exit', acts, _⟩ := image e mem noCall
  rw [exit] at exit'
  obtain ⟨y, there, at_, val, into⟩ := exit_end h premises.accepts premises.reads mem' exit' call'
  by_cases none_ : gone = []
  · have same : e'.acts = e.acts := by rw [acts, none_, List.map_nil, List.append_nil]
    rw [same] at into
    refine ended_along h premises.laws premises.accepts premises.reads premises.validity there at_ into along formed made
      left.beside outer entries ?_
    rw [val]
    exact value
  have recording := ExitHistory.recording (premises.runsAt free reach).source
  have whole := end_whole h (premises.runsAt free reach) others
    (closed_roots premises.laws (made_closed mem' away acts) h.wellFormed formed) made.places ran left
  have refs : RefsLast (st0.applyAll e.acts) f.readAct (m.afterRow s t acc).trace a := by
    have last := end_refs (t' := t) recording (row_logged (premises.runsAt free reach) h.ready h.at_ ran) left
      (fun _ mem => nomatch mem) whole
    rwa [List.append_nil] at last
  have valid : Reader.validAt (st0.applyAll e.acts) f.readAct (m.afterRow s t acc).trace [] a = true := by
    have first := end_valid (t' := t) (ends := []) left fun x mem => nomatch (show x ∈ ([] : List Root) from mem)
    rwa [List.append_nil] at first
  obtain ⟨last, _, taken, same⟩ := leaves_end premises.validity gone (prior := prior_) valid refs
    fun x mem => ⟨(made.places x).trans (reading_place (bound x mem)), spent t acc rs ran x mem⟩
  rw [acts] at into
  have fits : st0.actsFormed (e.acts ++ gone.map Act.leave) = true := by
    rcases DescribeProof.Formed.enters_transfer (R.derives src) (.step into) with ⟨_, eq⟩ | listed
    · rw [eq]
      rfl
    · rw [show stateAt (R.symbolic src) (R.derives src) (SPt.of f.point) = some st0 from h.state] at listed
      exact h.formed _ listed
  have entry := (acts_keep premises.laws along.taken h.wellFormed formed along.admits).1
  have beside : Beside f.readAct aside a.store t := left.beside
  refine ends_at h premises.laws premises.accepts premises.reads there at_ into (along.taken.append taken) fits
    (fun start sig begins sameFn z param => ⟨fun act mem => ?_, fun p held place given refers => ⟨fun q sel => ?_, ?_⟩⟩)
    fun v holds _ => ?_
  · rcases List.mem_append.1 mem with mem | mem
    · exact (made.params start sig begins sameFn z param).1 act mem
    · obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
      exact fun is => nomatch is
  · rw [Machine.afterRow_store]
    have place : a.place z = some p := place
    have given : a.entry.get? p = some held := given
    rw [made.places] at place
    rw [entry] at given
    exact (beside.get? q.path (outer start sig begins sameFn z param p held place given refers q sel)).symm
  · obtain ⟨root, has, eq⟩ := (made.params start sig begins sameFn z param).2
    have one := entries root has
    rw [eq, h.own] at one
    exact (same _ (one.trans (by rw [afterRow_events]))).trans (premises.validity _ _).1.symm
  · obtain ⟨u, before, keeps, covers | ⟨eq, _⟩⟩ :=
      DescribeProof.Formed.leaves_back taken (held_leaves gone) v holds
    · rw [val, State.applyAll_append, DescribeProof.Formed.leaves_content (held_leaves gone)]
      exact DescribeProof.Formed.content_keeps keeps (value u before covers)
    · exact absurd (List.map_eq_nil_iff.1 eq) none_

end Second

end Kernel.FormsProof
