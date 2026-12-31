module

public import Whitefoot.CallProof.MemberHistory
public import Whitefoot.ConcurrencyProof.StepKeeps

/-! # A member's owed consumption and the trace exception [EXEC-2, PAR-1] -/

@[expose] public section


namespace Kernel.CallProof

variable {Q T : Type} [DecidableEq T] {c : Started SiteCode} {env : Env}
  {J : Judges Q} {view : LaunchReading SourcePt Q T} {ms : Nat → Machine SourcePt}
  {p t i n : Nat} {e : Event} {x : ActId} {a : Access}

omit [DecidableEq T] in
private theorem flagged_later {m m' : Machine SourcePt}
    (reach : Reaches c env (Machine.start c) m) (rest : Reaches c env m m')
    (flag : m.objectReleaseAt i = true) : m'.objectReleaseAt i = true := by
  induction rest with
  | refl => exact flag
  | step u v w src step _ ih =>
    exact ih (reach.tail step) (ChildEvents.flag_step (OtherStep.Inv.path reach (OtherStep.Inv.start c))
      (FrameStep.inv_reaches reach (FrameStep.inv_start c)) step flag)

/-- Use the facts at the original endpoint even when its chosen path has
several turns in the suffix of the trace. -/
def MemberEndpoint (c : Started SiteCode) (env : Env) (J : Judges Q)
    (view : LaunchReading SourcePt Q T) (m : Machine SourcePt) : Prop :=
  SitesFaithfulIn c J (viewsAt c view.views m) (denotesAt c env (launchDenotes view) m) env m ∧
    CopiesUnnamedIn c env m ∧ PermittedChoice J (viewsAt c view.views m) env

/-- Launch and waiting facts independent of decision-cell confinement. -/
def MemberRows (c : Started SiteCode) (env : Env) (J : Judges Q)
    (view : LaunchReading SourcePt Q T) (m : Machine SourcePt) : Prop :=
  (LaunchesFitIn c J (viewsAt c view.views m) (denotesAt c env (launchDenotes view) m) env m ∧
    WaitingRowsIn c (viewsAt c view.views m) env m) ∧
    CopiesUnnamedIn c env m ∧ PermittedChoice J (viewsAt c view.views m) env

theorem MemberEndpoint.rows {m : Machine SourcePt} (h : MemberEndpoint c env J view m) :
    MemberRows c env J view m :=
  ⟨⟨h.1.1, h.1.2.1⟩, h.2⟩

theorem RedirectRows.endpoint (D : RedirectRows c env J view) :
    AfterRaceFree c env (MemberRows c env J view) := by
  intro m m' src reach free step
  exact ⟨⟨D.fits _ _ src reach free step, D.waits _ _ src reach free step⟩,
    D.copies _ _ src reach free step, LaunchViews.permittedChoice_viewsAt D.permitted (reach.tail step)⟩

theorem RedirectInputs.endpoint (D : RedirectInputs c env J view) :
    AfterRaceFree c env (MemberEndpoint c env J view) := by
  intro m m' src reach free step
  exact ⟨⟨D.fits _ _ src reach free step, D.waits _ _ src reach free step⟩,
    D.copies _ _ src reach free step, LaunchViews.permittedChoice_viewsAt D.permitted (reach.tail step)⟩

/-- No close below this launch can receive an object's state. An ordinary
queued consumption needs write permission, which is impossible at a
handle-free object's root. Only the machine's marked cleanup remains. -/
theorem MemberRows.program (end_ : MemberRows c env J view (ms p))
    (run : RunTo c env ms p)
    (counted : ∀ m, PassesThrough c env (ms p) m → HandlesCountedIn m)
    {j st g members cells next y k} (L : MemberLaunch c env ms p j st g members cells next y k)
    (lt : t < p) (at_ : AtTurn ms t i e) (kind : e.kind = .access a)
    (under : y <+: e.origin) (made : MadeAt ms t n e.strand x a)
    (program : (ms p).objectReleaseAt i = false) : ¬ OwnRelease (ms t) e.strand a := by
  rintro ⟨consume, ⟨obj, o, root, ob, found, zero⟩, actor, look, owes⟩
  obtain ⟨early, below⟩ := L.before_access run lt at_ kind under
  obtain ⟨b, occurs, starts, first, _⟩ := L.occurs run L.begins.lt (Nat.le_refl _)
  have le := Nat.le_of_lt lt
  have reach := run.started le
  have rest := run.reaches le (Nat.le_refl _)
  have path : Reaches c env b.start (ms t) := by rw [first]; exact run.reaches early le
  obtain ⟨sites, names, permitted⟩ := end_
  have record := (LaunchAccesses.keptThroughRows sites permitted names occurs starts path rest).records
    _ _ look below
  obtain ⟨src, step⟩ := run.2 t lt
  obtain ⟨same, live, _⟩ := cause reach step made.listed
  have step' := by_strand step same live look (by rw [StepKeeps.owesRuns reach look owes]; exact id)
  obtain ⟨q, qs, pending⟩ := List.exists_cons_of_ne_nil owes
  have news := LaunchAccesses.owedNews (Ordinary.originalCell names occurs) reach step' look pending record
  rcases news.events i e a at_.fresh at_.seen kind under with ⟨_, _, admitted⟩ | flag
  · obtain ⟨_, _, move⟩ := StrandTrace.moves reach step live
    have active := move.adds.active _ _ same.symm look
    have past : PassesThrough c env (ms p) (ms t) := ⟨reach, rest⟩
    have good : MemberStands.Good c env (ms t) :=
      ⟨reach, counted _ past, HeldLive.All.passed counted past⟩
    cases obj with
    | shared =>
      have held := ChildWalk.held_admitted admitted (show a.place.root = .state o by rw [root]; rfl)
      obtain ⟨obj', found', pos⟩ := good.reached look active (StrandReach.writeHolding_sub held)
      cases Option.some.inj (found.symm.trans found')
      exact pos zero
    | frozen | word => simp [Access.admitted, root, ObjKind.root, consume] at admitted
  · exact Bool.eq_false_iff.mp program (flagged_later (reach.tail step)
      (run.reaches lt (Nat.le_refl _)) flag)

/-- Pass from the physical layers of each program access to the view
and place reading chosen for each event at the endpoint. -/
theorem RedirectInputs.covered (D : RedirectInputs c env J view)
    {H : Machine SourcePt → Prop} (extra : AfterRaceFree c env H)
    (indexed : ∀ ms p, RunTo c env ms p → MemberEndpoint c env J view (ms p) → H (ms p) →
      ∀ before last, TraceCut (ms p) before last →
      (∀ m, PassesThrough c env (ms p) m → HandlesCountedIn m) ∧
      ∀ t, t < p → ∀ n s x a, MadeAt ms t n s x a → ¬ OwnRelease (ms t) s a →
        Layers c env view ms p t n s x a) :
    MemberAccessesCovered c env view.views (physical c view.views (launchDenotes view)) := by
  have facts : AfterRaceFree c env (fun m => MemberEndpoint c env J view m ∧ H m) :=
    fun m n src reach free step => ⟨D.endpoint m n src reach free step, extra m n src reach free step⟩
  apply memberAccesses_of_indexed facts
  intro ms p run end_ before last cut t i e a lt event kind program j st g members cells next y k L free under
  obtain ⟨counted, all⟩ := indexed ms p run end_.1 end_.2 before last cut
  obtain ⟨n, x, _, made, _⟩ := event.made run lt kind
  obtain ⟨early, below⟩ := L.before_access run lt event kind under
  have named := end_.1.rows.program run counted L lt event kind under made program
  exact (all t lt n _ x a made named _ _ _ _ _ _ _ _ L early free below).actual

end Kernel.CallProof
