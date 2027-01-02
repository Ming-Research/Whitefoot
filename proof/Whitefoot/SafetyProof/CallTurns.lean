module

public import Whitefoot.DescribeProof.WaysKept.HostEvents
public import Whitefoot.SafetyProof.EdgeSettling
public import Whitefoot.SafetyProof.EdgeTracking
public import Whitefoot.SafetyProof.Ownership

/-! # A call on one history leaves its caller's references alone (part L8, #2259)

`WaysKept.called_quiet` and `WaysKept.host_quiet` take race freedom of every
execution. Here the same is proved from facts of the strict predecessors on one
history (`TurnFacts`). A call member may make the call. It reads the activation
of its starter, so the conclusion is about that activation (`Frame.readAct`) and
not about the member's own. -/

@[expose] public section


namespace Kernel.SafetyAssembly.Input

open DescribeProof StateProof ReadyArrivalsProof

/-- What the lemmas on the turns of one history take of it. The rows and the
absence of races are asked only of machines before the newest. -/
structure TurnFacts {R : Reader} (w : Witness R) (src : SourceProgram) (env : Env) (start : EntryStart)
    (received : start.Formed) (m : Event) (xs : Path) : Prop where
  accepts : R.Accepts src
  formed : SitesFormed (R.code src)
  texts : ReaderTexts (R.code src).base.params (R.code src).base.source
  once : (R.typing src).SettlesAsRows (R.code src).base.params (R.code src).base.source
  places : RowsNameTheirPlaces (P := SourcePt) (R.started src start received) env
  execution : Execution (R.started src start received) env (m :: xs)
  limit : NoneTaken m
  apart : ∀ u ys, u :: ys <:+ xs → ¬ Race u.trace
  rows : ∀ u ys, u :: ys <:+ xs →
    RowsRealize (R.started src start received) env (R.cells src) (R.answers src) (R.bodies src) w.nodeOf w.ownVal u

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {m n made : Event} {xs later earlier prior : Path} {s : StrandId} {act : ActId}
  {g : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}

/-- Race freedom of every execution gives the facts of one. -/
theorem TurnFacts.of_runs (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: xs)) (none_ : NoneTaken m) :
    TurnFacts w src env start received m xs := by
  have reached : ∀ u ys, u :: ys <:+ xs →
      Reaches (R.started src start received) env (Machine.start (R.started src start received)) u :=
    fun u ys part => newest_reached (execution_suffix _ u ys ex (part.trans (List.suffix_cons _ _)))
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, real, _⟩ := codeRealizes h.accepts h.ownership free h.unlaunched
  exact ⟨h.accepts, h.contexts.sites, h.rows.texts, h.rows.once, h.contexts.places, ex, none_,
    fun u ys part => free u (reached u ys part),
    fun u ys part => (real u trivial).1 (noneTaken_suffix xs m u ys ex none_ (part.trans (List.suffix_cons _ _)))⟩

/-- A machine at which a call member is about to run is none of those the
whole-run lemmas speak of: there every frame that runs reads its own activation. -/
theorem member_not_landed (ready : Ready n s g) (member : g.readAct ≠ g.act) :
    ¬ LandsAt w permits src env start received n :=
  fun h => member (Others.read_ready h ready)

/-- Events that bind no reference to a root keep its last binding. -/
theorem last_unbound {r : Root} : ∀ (es : List Kernel.Event) (t : History),
    (∀ e ∈ es, ∀ ts b, e.kind ≠ .refBind r ts b) → lastBind (t ++ es.toArray) r = lastBind t r
  | [], t, _ => by simp
  | e :: es, t, quiet => by
    rw [ConsumeKeeps.append_cons_toArray,
      last_unbound es (t.push e) (fun v hv => quiet v (List.mem_cons_of_mem _ hv)), Creation.last_push]
    split
    · rename_i q ts b kind
      have ne : q ≠ r := fun eq => quiet e List.mem_cons_self ts b (eq ▸ kind)
      simp [ne]
    · rfl

/-- Between two machines of a history no binding of an activation gets a
reference, if none of its rows executed there records one. -/
theorem TurnFacts.turns_quiet (H : TurnFacts w src env start received m xs)
    (ready : Ready made s g) (own : g.readAct = act) :
    ∀ (later : Path) (n : Event), made :: earlier <:+ n :: later → n :: later <:+ m :: xs →
      (∀ u ys, u :: ys <:+ later → earlier.length ≤ ys.length → ∀ g', Ready u s g' → g'.readAct = act →
        ∀ st t es ctl, u.strand? s = some st →
        execRow st.reach (Code.rowAt (R.code src) g'.point g'.act) u.store [] = .ok t es ctl →
        ∀ r ts b, RowEvent.refBind r ts b ∉ es) →
      FrameSteps.Quiet act made.trace n.trace := by
  intro later
  induction later with
  | nil =>
    intro n inside _ _
    rcases List.suffix_cons_iff.mp inside with eq | shorter
    · obtain ⟨rfl, _⟩ := List.cons.inj eq
      exact fun _ => rfl
    · exact absurd (List.suffix_nil.mp shorter) (List.cons_ne_nil _ _)
  | cons u ys ih =>
    intro n inside sub silent
    rcases List.suffix_cons_iff.mp inside with eq | shorter
    · obtain ⟨rfl, _⟩ := List.cons.inj eq
      exact fun _ => rfl
    have older := (List.suffix_cons n (u :: ys)).trans sub
    have before := ih u shorter older fun v zs part => silent v zs (part.trans (List.suffix_cons _ _))
    have ex := execution_suffix _ n (u :: ys) H.execution sub
    have exU := execution_suffix _ u ys H.execution older
    have noneN := noneTaken_suffix xs m n (u :: ys) H.execution H.limit sub
    have noneU := noneTaken_suffix xs m u ys H.execution H.limit older
    have past : u :: ys <:+ xs := by
      rcases List.suffix_cons_iff.mp sub with eq | inner
      · rw [(List.cons.inj eq).2]
        exact List.suffix_refl _
      · exact (List.suffix_cons _ _).trans inner
    obtain ⟨present, owner, allocated⟩ :=
      reading_owner exU noneU H.accepts H.formed H.texts H.once shorter ready own
    refine before.trans fun x => ?_
    have unbound := step_bindings (act := act) (x := x) w (H.apart u ys past) ex noneN H.places
      (fun z zs part => H.rows z zs (part.trans past)) allocated ?_
    · obtain ⟨⟨_, step⟩, _⟩ := execution_tail ex
      obtain ⟨added, append⟩ := StateOrder.step_pre (newest_reached exU) step
      rw [StepCounts.stepEvents_append append.symm] at unbound
      rw [trace_append_of_list append]
      exact last_unbound added u.trace unbound
    · intro t st taken found due runs g' rest stack same fn j _ t' es ctl res ts b mem
      obtain ⟨_, _, raw, _⟩ := ConsumeKeeps.stepBy_commit taken
      obtain ⟨live, ⟨z, look, active⟩, _⟩ := stepStrand_next_shape raw
      obtain rfl := Option.some.inj (found.symm.trans look)
      have now : Ready u t g' := ⟨live, st, found, active, due, runs, rest, stack⟩
      obtain ⟨there, other, _⟩ :=
        reading_owner exU noneU H.accepts H.formed H.texts H.once (List.suffix_refl _) now same.symm
      obtain rfl := owner.unique other present there
      exact silent u ys (List.suffix_refl _) (Nat.le_of_succ_le_succ shorter.length_le) g' now same.symm
        st t' es ctl found res _ ts b mem

/-- From the row by which an activation left for a callee to a later machine,
before which it executed no row again, no binding of it gets a reference. The
frame that made the call may be a call member's. -/
theorem TurnFacts.called_quiet (H : TurnFacts w src env start received m xs) (sub : prior <:+ m :: xs)
    {c : Control SourcePt} (calls : c.Calls) (row : CallRow R src prior s act made earlier g strand store events c)
    (before : n :: later <:+ prior) (after : earlier.length < later.length) :
    FrameSteps.Quiet act made.trace n.trace ∧ FrameStep.Allocated made act := by
  have within := before.trans sub
  have madeIn := row.before.trans sub
  have inside : made :: earlier <:+ later :=
    List.suffix_of_suffix_length_le row.before ((List.suffix_cons _ _).trans before) (Nat.succ_le_of_lt after)
  refine ⟨H.turns_quiet row.ready row.own later n (inside.trans (List.suffix_cons _ _)) within ?_,
    (reading_owner (execution_suffix _ made earlier H.execution madeIn)
      (noneTaken_suffix xs m made earlier H.execution H.limit madeIn) H.accepts H.formed H.texts H.once
      (List.suffix_refl _) row.ready row.own).2.2⟩
  intro u ys part size g' ready own st t es ctl found res
  rcases Nat.lt_or_eq_of_le size with lt | eq
  · exact absurd ready (row.last u ys (part.trans ((List.suffix_cons _ _).trans before)) lt g' own)
  have same : u :: ys = made :: earlier :=
    (List.suffix_of_suffix_length_le part inside (by simp [eq])).eq_of_length (by simp [eq])
  obtain ⟨rfl, rfl⟩ := List.cons.inj same
  obtain rfl := ready_frame ready row.ready
  obtain rfl := Option.some.inj (found.symm.trans row.running)
  have one := res.symm.trans row.row
  injection one with _ _ ctlEq
  subst ctlEq
  exact WaysKept.calls_bind_none calls res

/-- A host call gives its caller no reference, up to the machine that has the
host's outcome. -/
theorem TurnFacts.host_quiet (H : TurnFacts w src env start received m xs) {now last : Event}
    (within : now :: prior <:+ m :: xs) {fn : HostFn} {args : List Owned} {waits : Bool} {dest : Place}
    {writes : List Place} {next : SourcePt} {v : Held} {values : List Held}
    {params : List (RootEntry (R.setting src).toRelSetting)}
    (row : CallRow R src prior s act made earlier g strand store events (.host fn args waits dest writes next))
    (given : HostGives R src made g strand store fn args writes params v values)
    (ok : HostWrote (now :: prior) s made earlier g strand store events fn args waits dest writes next v values last) :
    FrameSteps.Quiet act made.trace last.trace := by
  have sub := (List.suffix_cons now prior).trans within
  have calls : (Control.host fn args waits dest writes next).Calls := trivial
  unfold HostWrote at ok
  dsimp only at ok
  split at ok
  · obtain ⟨before, rest, _, _, here, lt, _⟩ := ok
    exact (H.called_quiet sub calls row (later := before :: rest) here (Nat.lt_succ_of_lt lt)).1
  · obtain ⟨_, _, run⟩ := ok
    have reach := newest_reached (execution_suffix _ made earlier H.execution (row.before.trans sub))
    have record := (FrameReach.struct_reaches reach).inv.record
    have first : FrameSteps.Quiet act made.trace (made.afterRow s store events).trace := by
      rw [RowKept.trace_after _ record]
      apply FrameSteps.quiet_append
      intro k hk r ts b eq
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
      cases e with
      | access => cases eq
      | refBind r' ts' b' => exact (WaysKept.calls_bind_none calls row.row _ _ _ he).elim
    refine first.trans ((WaysKept.immediate_silent ?_ run).quiet act)
    obtain ⟨_, _, _, targets, _, passed, fit, _⟩ := given
    rw [← passed.2.2.2.2]
    intro x hx
    obtain ⟨_, _, _, _, rfl, _⟩ := WaysKept.host_pair_typed fit hx
    rfl

#print axioms TurnFacts.of_runs
#print axioms TurnFacts.called_quiet
#print axioms TurnFacts.host_quiet

end Kernel.SafetyAssembly.Input
