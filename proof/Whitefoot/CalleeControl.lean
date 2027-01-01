module

public import Whitefoot.CalleeInstall

/-! # The stack left by a row's control -/

@[expose] public section


namespace Kernel.CalleeRows

open FrameStep StepWalk ReadyArrivalsProof StrandOrigins DescribeProof.MemberStacks

variable {ms : Ledger} {c : Started SiteCode} {m n u : Machine SourcePt} {x : Strand SourcePt}
  {p : Option (Frame SourcePt)} {f : Frame SourcePt} {fs : Frames} {env : Env}

private theorem children (s : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach)
    (es : Launch.Entries SourcePt) (roles : ∀ e ∈ es, c.code.Good e.1 ∧ Wraps f.readAct e.1 ∧ SavedAt f e.1 ∧
      (∀ w, e.1.inside = some w → LaunchedAt c.code f.point.inside f.act w) ∧
      ∀ a, e.1.callAct? = some a → f.point.memberOf = none)
    (m : Machine SourcePt) (i : Nat) (ls : Listed ms f.origin (m.counts f.origin).started es.length) :
    let out := startMembers m s f.origin site cells r i es
    ∃ more, out.1.strands = m.strands ++ more ∧ ∀ z ∈ more,
      z.member = true ∧ z.starter = s ∧ z.id ∈ out.2 ∧ Fits ms c (some f) z := by
  induction es generalizing m i with
  | nil => exact ⟨[], (List.append_nil _).symm, by simp⟩
  | cons e es ih =>
    obtain ⟨q, args⟩ := e
    rw [List.length_cons] at ls
    obtain ⟨more, same, born⟩ := ih (fun e he => roles e (List.mem_cons_of_mem _ he))
      (startNext m s f.origin site cells r i q args) (i+1) (by
        rw [FrameReach.startNext_counts, ite_eq_left rfl]; exact ls.next)
    let z := Launch.childStrand s f.origin cells r (m.counts f.origin).started (q,args)
    refine ⟨z :: more, ?_, ?_⟩
    · rw [startMembers_cons, same, startNext, Machine.emit_strands]
      change (m.strands ++ [z]) ++ more = _
      rw [List.append_assoc]
      rfl
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | mem
      · have entry := roles (q,args) List.mem_cons_self
        exact ⟨rfl, rfl, List.mem_cons_self, Stack.child entry.1 entry.2.1 entry.2.2.1 (List.prefix_append _ _)
          ⟨rfl, ls _ (Nat.le_refl _) (by omega)⟩, True.intro,
          fun _ => ⟨f, .inr rfl, ⟨_, rfl⟩, rfl, entry.2.2.2.1, fun a called =>
            ⟨called_act entry.2.1 called (entry.2.2.2.2 a called), entry.2.2.2.2 a called⟩⟩, True.intro⟩
      · obtain ⟨member, eq, inside, fits⟩ := born v mem
        exact ⟨member, eq, List.mem_cons_of_mem _ inside, fits⟩

private theorem left (m : Machine SourcePt) (s : StrandId) (ks : List EvKind) (act : ActId) :
    ((m.emit s ks).dropActivation act).strands = m.strands := Machine.emit_strands m s ks

private theorem emitted (m : Machine SourcePt) (s : StrandId) (ks : List EvKind) (st : Strand SourcePt) :
    ((m.emit s ks).setStrand st).members = m.members := FrameSample.emit_members m s ks

private theorem listed {more before : Ledger} {o : StrandId} {d len : Nat}
    (future : Future ms n) (eq : n.members = before ++ more)
    (ls : Listed more o d len) : Listed ms o d len := by
  intro j lo hi
  obtain ⟨k, mem⟩ := ls j lo hi
  exact ⟨k, future.includes _ (by rw [eq]; exact List.mem_append_right _ mem)⟩

theorem Moving.control (mv : Moving ms c m x p) {ctl : Control SourcePt} {accs : List Access}
    {eff e : List Effect} {windows : List (ActId × List WindowExtent)}
    (same : u.strands = m.strands) (run : x.mode = .run) (empty : x.pending = [])
    (frames : x.frames = f :: fs)
    (h : applyControl env u {x with steps := x.steps + 1, windows} f fs ctl accs eff = .next n e)
    (known : Known m) (future : Future ms n)
    (grow : ∀ o, (m.counts o).started ≤ (n.counts o).started)
    (counts : u.counts f.origin = m.counts f.origin) (members : u.members = m.members)
    (hk : ctl.Settled c.code.Good) (roles : Roles c.code f ctl) : Aligned ms c n := by
  have stack : Stack ms c p (f :: fs) := frames ▸ mv.fits.1
  have rest : Stack ms c p fs := stack.rest
  have par : Parents c.code p (f :: fs) := frames ▸ mv.fits.2.2
  have good := stack.chain.1
  have positive : 0 < (u.counts f.origin).acts := by rw [counts]; exact known.inv.first _
  have home := known.inv.frames x (List.mem_of_find?_eq_some mv.look) f
    (by rw [frames]; exact List.mem_cons_self)
  have reserved := reservedGrow home grow
  have mode : ∀ xs, x.mode.Onward (Onward c xs) := fun xs => by rw [run]; trivial
  have go : ∀ {q : SourcePt}, c.code.Good q → SameRole q f.point →
      Onward c (f :: fs) q := by
    intro q at_ eq
    refine ⟨at_, ?_⟩
    intro h rest e
    cases e
    exact eq
  rcases roles with regular | ⟨es, cells, next, rfl, back, members⟩
  case inr =>
    have entries := fun e he => And.intro (hk.1 e he) (members e he)
    simp only [applyControl] at h
    split at h
    · cases h
      let pre := Launch.incrementSite u f.origin
      obtain ⟨ds, eq, recorded⟩ := StandingFrames.launch_members x.id f.origin (u.counts f.origin).sites
        cells x.reach es 0 pre
      obtain ⟨more, added, born⟩ := children x.id (u.counts f.origin).sites cells x.reach es entries pre 0
        (listed future (before := pre.members) (more := ds) eq recorded)
      have wide : (startMembers pre x.id f.origin (u.counts f.origin).sites cells x.reach 0 es).1.strands =
          m.strands ++ more := added.trans (congrArg (· ++ more) same)
      refine mv.ok.install mv.look mv.free (fun _ => mv.live) mv.wait wide rfl rfl rfl
        ⟨mv.fits.1, frames.symm ▸ go hk.2 back, mv.fits.2.2⟩ ?_
      intro z hz ne
      obtain ⟨member, starter, joined, fit⟩ := born z hz
      refine ⟨some f, ?_, fit⟩
      refine ⟨by rw [member]; simp, ?_⟩
      intro _ _
      rw [starter]
      exact ⟨Ne.symm ne, _, f, fs, _, _, _, strand?_setStrand_self _ rfl (append_lookup wide mv.look),
        mv.live, empty, frames, rfl, rfl, joined⟩
    · cases h
      refine mv.set ?_ rfl rfl rfl ⟨?_, mode _, ?_⟩
      · exact (Machine.emit_strands _ _ _).trans ((OwnStep.inOrderMembers_strands _ _ _ _ _).trans same)
      · dsimp only
        rw [ReplayEffects.inOrder_frames]
        let g := {f with point := next}
        have new : Stack ms c p (g :: fs) := stack.onward rfl rfl hk.2 back
        have read : g.readAct = f.readAct := same_read rfl back.1
        let pre := Launch.incrementSite u f.origin
        obtain ⟨ds, eq, recorded⟩ := StandingFrames.inOrder_members f.origin (u.counts f.origin).sites es 0 pre
        have saved : ∀ e ∈ es, SavedAt g e.1 := by
          intro e he w inside
          obtain ⟨names, eq⟩ := (members e he).2.1 w inside
          exact ⟨names, by rw [show g.point.inside = f.point.inside from back.2]; exact eq⟩
        refine new.children es _ (by rw [read]; exact fun e he => ⟨hk.1 e he, (members e he).1⟩) saved ?_
        exact listed future (before := pre.members) (more := ds)
          ((FrameSample.emit_members _ _ _).trans eq) recorded
      · dsimp only
        rw [ReplayEffects.inOrder_frames]
        refine (par.onward (g := {f with point := next}) rfl rfl back).children es ?_ _
        intro e he
        refine ⟨fun w inside => ?_, fun a called => ?_⟩
        · show LaunchedAt c.code next.inside f.act w
          rw [show next.inside = f.point.inside from back.2]
          exact (members e he).2.2.1 w inside
        · have free := (members e he).2.2.2 a called
          exact ⟨called_act (members e he).1 called free, back.1.trans free⟩
  cases ctl with
  | goto next =>
    simp only [applyControl] at h
    cases h
    exact mv.set same rfl rfl rfl ⟨stack.onward rfl rfl hk regular, mode _, par.onward rfl rfl regular⟩
  | call entry args dests resume =>
    simp only [applyControl] at h
    cases h
    refine mv.set ?_ rfl rfl rfl ⟨?_, mode _,
      (par.onward (g := { f with point := resume }) rfl rfl regular.2).free regular.1⟩
    · exact (OwnStep.setCounts_strands _ _ _).trans ((Machine.emit_strands _ _ _).trans same)
    · exact (stack.onward (g := { f with point := resume }) rfl rfl hk.2 regular.2).top hk.1 regular.1 rfl
        (fun first => (Nat.ne_of_gt positive) first.1)
  | ret results =>
    cases fs <;> simp only [applyControl] at h
    all_goals repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; exact mv.ok.keep ((Machine.emit_strands _ _ _).trans same))
      | (cases h; exact mv.set ((lifecycleWrite_strands (by assumption)).trans same) rfl rfl rfl ⟨rest, mode _, par.2⟩)
      | (cases h; exact mv.set ((writePairs_strands (by assumption)).trans ((left _ _ _ _).trans same))
          rfl rfl rfl ⟨rest, mode _, par.2⟩)
      | (cases h; exact mv.set ((Machine.lastReturn_strands _ _ _).trans same) rfl rfl rfl ⟨rest, mode _, par.2⟩)
  | tail entry args rel =>
    simp only [applyControl] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h
         refine mv.set ?_ rfl rfl rfl ⟨?_, mode _, Parents.free par.2 regular⟩
         · exact (OwnStep.setCounts_strands _ _ _).trans ((Machine.emit_strands _ _ _).trans same)
         · refine ⟨?_, List.forall_mem_cons.mpr ⟨Tagged.body regular
             (fun first => (Nat.ne_of_gt positive) first.1), rest.tags⟩, Homes.free regular rest.homes⟩
           intro l before ch
           have old := stack.extend l before ch
           exact fresh hk regular old.2.1 old.rest)
  | start entry args dest next walk =>
    simp only [applyControl] at h
    cases h
    let child := f.origin ++ [(u.counts f.origin).started]
    let z : Strand SourcePt :=
      { id := child, frames := [{ point := entry, act := (child,0), origin := child }],
        resultTo := dest, resultRelease := walk }
    refine mv.ok.install (more := [z]) mv.look mv.free (fun _ => mv.live) mv.wait ?_ rfl rfl rfl
      ⟨stack.onward rfl rfl hk.2 regular.2, mode _, par.onward rfl rfl regular.2⟩ ?_
    · exact (Machine.emit_strands _ _ _).trans (congrArg (· ++ [z]) same)
    · intro v hv _
      rw [List.mem_singleton.mp hv]
      refine ⟨none, ?_, ?_, True.intro, Parents.free True.intro regular.1⟩
      · refine ⟨fun _ => rfl, ?_⟩
        intro impossible
        cases impossible
      · refine Stack.single (f := { point := entry, act := (child,0), origin := child }) hk.1 regular.1 ?_
        rintro ⟨_, k, mem⟩
        have used := future.earlier (child,k) mem (reservedChild reserved (by
          rw [ReplayEffects.setStrand_counts, counts_emit, Lineage.countsSet, ite_eq_left rfl]
          exact Nat.lt_succ_self _))
        have old : (child,k) ∈ m.members := by
          rw [← members]
          rw [emitted] at used
          exact used
        have bad := known.used _ old f.origin (u.counts f.origin).started (List.prefix_refl _)
        rw [counts] at bad
        exact (Nat.lt_irrefl _ bad)
  | join next | joinOne _ next =>
    simp only [applyControl] at h
    all_goals try split at h
    all_goals first
      | (cases h; done)
      | (cases h
         refine mv.set same rfl rfl rfl ⟨stack.onward rfl rfl good ⟨rfl, rfl⟩, ⟨hk, ?_⟩, par.onward rfl rfl ⟨rfl, rfl⟩⟩
         intro g rest eq
         cases eq
         exact regular)
  | overlap => exact regular.elim
  | create kind walk v dest next =>
    simp only [applyControl] at h
    split at h
    · cases h
      exact mv.set ((OwnStep.setCounts_strands _ _ _).trans ((create_strands (by assumption)).trans same))
        rfl rfl rfl ⟨stack.onward rfl rfl hk regular, mode _, par.onward rfl rfl regular⟩
    · cases h
  | share o dest next =>
    simp only [applyControl] at h
    split at h
    · cases h
      exact mv.set ((OwnStep.share_strands (by assumption)).trans same)
        rfl rfl rfl ⟨stack.onward rfl rfl hk regular, mode _, par.onward rfl rfl regular⟩
    · cases h
  | close | input => exact hk.elim
  | scopeExit ends rel next =>
    simp only [applyControl] at h
    split at h
    · cases h
      refine mv.set ?_ rfl rfl rfl ⟨stack.onward rfl rfl hk regular, mode _, par.onward rfl rfl regular⟩
      split
      · exact same
      · exact (Machine.emit_strands _ _ _).trans same
    · cases h
  | atomicBegin target header next =>
    simp only [applyControl] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; exact mv.set ((OwnStep.begins_strands (by assumption)).trans same) rfl rfl rfl
           ⟨mv.fits.1, frames.symm ▸ go hk.2 regular.2, mv.fits.2.2⟩)
  | atomicEnd next =>
    simp only [applyControl] at h
    split at h
    · cases h
      exact mv.set ((OwnStep.complete_strands _ (by assumption)).trans same) rfl rfl rfl
        ⟨stack.onward rfl rfl hk regular, mode _, par.onward rfl rfl regular⟩
    · cases h
  | host fn args waits dest writes next =>
    simp only [applyControl] at h
    split at h
    · split at h
      · cases h
      · cases h
        refine mv.set ((Machine.emit_strands _ _ _).trans same) rfl rfl rfl
          ⟨stack.onward rfl rfl hk regular, ⟨hk, ?_⟩, par.onward rfl rfl regular⟩
        intro g rest eq
        cases eq
        exact ⟨rfl, rfl⟩
    · split at h
      · cases h
      · rename_i wrote
        split at h
        · rename_i stored
          cases h
          exact mv.set ((lifecycleWrite_strands stored).trans ((writePairs_strands wrote).trans
            ((Machine.emit_strands _ _ _).trans same))) rfl rfl rfl ⟨stack.onward rfl rfl hk regular, mode _, par.onward rfl rfl regular⟩
        · cases h
  | endExecution fn args status dest =>
    simp only [applyControl] at h
    split at h
    · cases h
    · cases h
      exact mv.ok.keep ((OwnStep.setCounts_strands _ _ _).trans ((Machine.emit_strands _ _ _).trans same))

end Kernel.CalleeRows
