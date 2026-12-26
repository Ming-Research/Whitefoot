import Whitefoot.DescribeProof.SiteLaunch
import Whitefoot.DescribeProof.SiteHistory

/-!
# The step by which a member's frame returns (part L8, #2024)

A member's frame past its statement's call returns no result (`return_row`):
the step ends its activation, whose bindings leave scope, and runs the frame
directly below, which `Below` gives (`return_step`). The activation that reached
the site executes that frame's row next, so the step is the one to the machine
at which it arrives again (`returned`). The store is as it was at the bindings
above the origin that reached the site, and each reference of that activation
is as valid as it was.
-/

namespace Kernel
namespace DescribeProof
namespace MemberStacks

open FrameStep Lineage StrandOrigins EndOf StepWalk ReadyArrivalsProof SitePlaces StrandLocal SiteHistory

variable {c : SiteCode} {env : Env} {a n : Machine SourcePt} {s : StrandId}

/-- The row of a member's returning point returns no result. -/
theorem return_row {pt : SourcePt} {caller act : ActId} {r : StrandReach} {before after : Store}
    {events : List RowEvent} {ctl : Control SourcePt} (member : pt.caller = some caller)
    (returns : pt.returnsMember = true)
    (run : execRow r (Code.rowAt c pt act) before [] = .ok after events ctl) :
    after = before ∧ events = [] ∧ ctl = .ret [] := by
  cases site : c.siteAt pt with
  | none =>
    have row : (Code.rowAt c pt act : Row SourcePt) = .outside "a member entry without its site" := by
      show c.rowAt pt act = _
      simp only [SiteCode.rowAt, site, sourceRowOf, sourceRowWith, member]
    rw [row] at run
    cases run
  | some s =>
    have row : (Code.rowAt c pt act : Row SourcePt) = .finish (.ret []) := by
      show c.rowAt pt act = _
      simp only [SiteCode.rowAt, site, member, returns, ↓reduceIte]
    rw [row] at run
    cases run
    exact ⟨rfl, rfl, rfl⟩

/-- A return of no result to a frame below ends the activation. -/
private theorem ret_next {accs : List Access} {eff e : List Effect} {m : Machine SourcePt} {st : Strand SourcePt}
    {g f : Frame SourcePt} {rest : List (Frame SourcePt)}
    (h : applyControl env m st g (f :: rest) (.ret []) accs eff = .next n e) :
    n = ((m.emit st.id (activationEnd m g.act)).dropActivation g.act).setStrand { st with frames := f :: rest } := by
  simp only [applyControl, List.isEmpty_cons, Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.map_nil,
    List.zip_nil_right, ite_self, writePairs] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; rfl)

/-- Events that end the scope of bindings of activations not above an
activation's origin leave every reference it holds as valid as it was. -/
private theorem ends_valid {act : ActId} (name : String) : ∀ (new : List Event) (t : History),
    (∀ e ∈ t.toList, BoundAbove e) →
    (∀ e ∈ new, ∃ roots, e.kind = .scopeEnd roots ∧
      ∀ r ∈ roots, ∃ (b : ActId) (x : String), r = .binding b x ∧ ¬ b.1 <+: act.1) →
    refValid (t ++ new.toArray) (.binding act name) = refValid t (.binding act name)
  | [], t, _, _ => by simp
  | e :: new, t, bound, ends => by
    obtain ⟨roots, kind, apart⟩ := ends e List.mem_cons_self
    have whole : t ++ (e :: new).toArray = t.push e ++ new.toArray := by simp
    have bound' : ∀ e' ∈ (t.push e).toList, BoundAbove e' := by
      intro e' he
      rw [Array.toList_push] at he
      rcases List.mem_append.1 he with he | he
      · exact bound e' he
      · rw [List.mem_singleton.1 he]
        intro r ts b k
        rw [kind] at k
        cases k
    rw [whole, ends_valid name new (t.push e) bound' fun e' he => ends e' (List.mem_cons_of_mem _ he)]
    exact valid_end bound kind apart name

/-- The step from a machine at which a member's frame returns next, where it
does not keep the strand's record. -/
theorem return_step {b : Started SiteCode} (known : SourceRows b) (reach : Reaches b env (Machine.start b) a)
    (none_ : NoneTaken a) {g : Frame SourcePt} (ready : Ready a s g) {act : ActId}
    (called : g.point.caller = some act) (returns : g.point.returnsMember = true) {from_ : StepSource}
    (step : stepAt b env a from_ = some n) (live : n.ended = none) (changed : ¬ n.strand? s = a.strand? s)
    (bound : ∀ e ∈ a.trace.toList, BoundAbove e) :
    ∃ f : Frame SourcePt, Below b.code act g.point f ∧ MemberFrame b.code act g ∧ Ready n s f ∧
      SameOn (AboveOrigin act.1) a.store n.store ∧
      ∀ name, refValid n.trace (.binding act name) = refValid a.trace (.binding act name) := by
  obtain ⟨going, x, hs, active, owes, mode, callers, fr⟩ := ready
  have id : x.id = s := by simpa using List.find?_some hs
  have stack := ((good known reach none_).stands x (List.mem_of_find?_eq_some hs)).stack
  rw [fr] at stack
  obtain ⟨f, rest, eq, below⟩ := (parts stack).1 act called
  have member := member_frame stack called
  subst eq
  have own : from_.concerns = s := by
    by_cases own : from_.concerns = s
    · exact own
    · have := ((frameRecords (Started SiteCode) SourcePt b env a n from_ reach step).1 s (Ne.symm own) changed).1
      rw [hs] at this
      cases this
  cases from_ with
  | host t =>
    have ts : t = s := own
    subst ts
    simp only [stepAt] at step
    split at step
    · simp [produceStep, hs, mode] at step
    · cases step
  | terminate =>
    have e := terminate_ended step
    rw [live] at e
    cases e
  | strand t =>
    have ts : t = s := own
    subst ts
    have taken : stepBy b env a t = some n := step
    obtain ⟨n', es, next⟩ := stepBy_next taken
    have same : commit n' es = n := by
      simp only [stepBy, next] at taken
      split at taken
      · exact Option.some.inj taken
      · cases taken
    subst same
    obtain ⟨_, _, room⟩ := stepStrand_next_shape next
    have row : rowStep b env a { x with steps := x.steps + 1 } = .next n' es := by
      simpa only [stepStrand, going, hs, active, room, Bool.false_eq_true, ↓reduceIte, owes, mode] using next
    simp only [rowStep] at row
    split at row
    · cases row
    · rename_i g' callers' fr'
      have fr' : x.frames = g' :: callers' := fr'
      obtain ⟨top, under⟩ := List.cons.inj (fr'.symm.trans fr)
      subst top
      subst under
      split at row
      · cases row
      · rename_i store evs ctl ran
        obtain ⟨kept, silent, rfl⟩ := return_row (c := b.code) called returns ran
        subst kept
        subst silent
        replace row : ∃ M : Machine SourcePt, M.strands = a.strands ∧ M.store = a.store ∧ M.trace = a.trace ∧
            applyControl env M { x with steps := x.steps + 1 } g' (f :: rest) (.ret [])
              (RowEvent.accesses []) (((RowEvent.accesses []).filter Access.shared).map fun _ => Effect.shared) =
                .next n' es :=
          ⟨_, by rw [Machine.noteClaims_strands, Machine.emit_strands],
            by rw [Machine.noteClaims_store, Machine.emit_store], by
              rw [ExitSeparate.noteClaims_trace]
              obtain ⟨new, eq, among⟩ := OtherSteps.emit_appends ({ a with store := a.store } : Machine SourcePt) x.id
                (([] : List RowEvent).map RowEvent.toEvKind)
              have none_ : new = [] := List.eq_nil_iff_forall_not_mem.mpr fun e he => by
                have := among e he
                cases this
              refine eq.trans ?_
              rw [none_]
              simp, row⟩
        obtain ⟨M, strands, stored, traced, row⟩ := row
        have made := ret_next row
        obtain ⟨k, origin⟩ := member.under
        have below' : ∀ y, ¬ AboveOrigin act.1 (.binding g'.act y) := by
          intro y h
          have := (h _ _ rfl).length_le
          rw [origin, List.length_append, List.length_singleton] at this
          omega
        refine ⟨f, below, member, ⟨live, ?_⟩, ?_, ?_⟩
        · refine ⟨{ x with steps := x.steps + 1, frames := f :: rest }, ?_, active, owes, mode, rest, rfl⟩
          show n'.strand? t = _
          rw [made]
          refine strand?_setStrand_self _ id ((strand?_same ?_ t).trans hs)
          rw [Machine.dropActivation_strands, Machine.emit_strands, strands]
        · show SameOn (AboveOrigin act.1) a.store n'.store
          rw [made, ReplayEffects.setStrand_store, Machine.dropActivation_store, Machine.emit_store, stored]
          exact drop_same a.store g'.act below'
        · intro name
          obtain ⟨new, eq, among⟩ := OtherSteps.emit_appends M x.id (activationEnd M g'.act)
          have trace : n'.trace = a.trace ++ new.toArray := by
            rw [made, ← traced]
            exact eq
          show refValid n'.trace _ = _
          rw [trace]
          refine ends_valid name new a.trace bound fun e he => ?_
          have kind := among e he
          rcases activationEnd_cases M g'.act with none' | ⟨roots, one, named⟩
          · rw [none'] at kind
            cases kind
          · rw [one] at kind
            refine ⟨roots, List.mem_singleton.1 kind, fun r hr => ?_⟩
            obtain ⟨y, eq⟩ := named r hr
            refine ⟨g'.act, y, eq, fun h => ?_⟩
            have := h.length_le
            rw [origin, List.length_append, List.length_singleton] at this
            omega

/-- The frame that stands below a member's is read in the activation that
reached the site. -/
theorem Below.reads {act : ActId} {pt : SourcePt} {f : Frame SourcePt} (h : Below c act pt f) : f.readAct = act := by
  cases h with
  | member _ _ _ _ _ _ _ point =>
    show PointReading.act f.point f.act = act
    rw [point]
    rfl
  | starter _ _ _ _ _ _ _ _ own point =>
    show PointReading.act f.point f.act = act
    rw [point, own]
    rfl

section Execution

variable {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}

/-- Where an activation arrives again and stood last at a member's return, the
newest step is that return, from the machine before. -/
theorem returned (known : MemberStacks.SourceRows (R.started src start received))
    (rows : ∀ last : Machine SourcePt, RowsStayLocalIn (R.started src start received) env last) {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} (ex : Execution (R.started src start received) env (m :: prior)) (none_ : NoneTaken m)
    {f : Frame SourcePt} (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f) {p : SourcePt}
    (point : R.lastPoint src prior s f = some p) (returns : p.returnsMember = true) :
    ∃ made earlier g, prior = made :: earlier ∧ LeftFrom prior s f.readAct made earlier g ∧ g.point = p ∧
      p.caller = some f.readAct ∧ Below (R.code src) f.readAct p f ∧ MemberFrame (R.code src) f.readAct g ∧
      SameOn (AboveOrigin f.readAct.1) made.store m.store ∧
      ∀ name, refValid m.trace (.binding f.readAct name) = refValid made.trace (.binding f.readAct name) := by
  obtain ⟨made, earlier, g, left, gp⟩ := last_left ex point
  obtain ⟨act, called⟩ : ∃ act, p.caller = some act := by
    cases h : p.caller with
    | some act => exact ⟨act, rfl⟩
    | none => simp [SourcePt.returnsMember, h] at returns
  have reads : act = f.readAct := by
    rw [← left.2.2.1]
    show act = PointReading.act g.point g.act
    rw [gp]
    show act = p.caller.getD g.act
    rw [called]
    rfl
  subst reads
  have ex' := execution_suffix _ made earlier ex (left.1.trans (List.suffix_cons _ _))
  have reach := newest_reached ex'
  obtain ⟨n, from_, sub, step, live, changed⟩ := left_changed ex left (arrives_any arrives) ready.1
  obtain ⟨f', below, member, ready', store, valid⟩ := return_step known reach
    (noneTaken_suffix prior m made earlier ex none_ (left.1.trans (List.suffix_cons _ _))) left.2.1
    (by rw [gp]; exact called) (by rw [gp]; exact returns) step live changed
    (bound_along (rows made) reach (.refl _))
  rcases List.suffix_cons_iff.mp sub with eq | shorter
  · injection eq with en ep
    subst en
    obtain rfl := ready_frame ready ready'
    rw [gp] at below
    exact ⟨made, earlier, g, ep.symm, left, gp, called, below, member, store, valid⟩
  · exact absurd ready' (left.2.2.2 n (made :: earlier) shorter (Nat.lt_succ_self _) f' below.reads)

end Execution

end MemberStacks
end DescribeProof
end Kernel
