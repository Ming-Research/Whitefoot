module

public import Whitefoot.DescribeProof.SiteFrames
public import Whitefoot.DescribeProof.SitePlaces

/-!
# The step that begins a site's members (part L8, #2024)

A strand comes to a member's entry above frames it did not have before only by
the row of the member's site, executed by the activation that reached it
(`launched_at`): no other control of a source's row puts a member on the stack
(`Low`). That row makes no access and no event, and the step leaves the store
as it was but for the activations it begins (`LaunchStep`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof
namespace MemberStacks

open FrameStep Lineage StrandOrigins EndOf StepWalk ReadyArrivalsProof SitePlaces StrandLocal

variable {c : SiteCode} {env : Env} {a m n : Machine SourcePt} {s : StrandId} {x st : Strand SourcePt}
  {f : Frame SourcePt} {callers : List (Frame SourcePt)}

/-! ## The other controls -/

/-- At `n` strand `s`, whose record was `x`, has no more frames than it had, or
has a frame at no member's point on top. -/
def Low (s : StrandId) (x : Strand SourcePt) (n : Machine SourcePt) : Prop :=
  ∀ y, n.strand? s = some y →
    y.frames.length ≤ x.frames.length ∨ ∃ g rest, y.frames = g :: rest ∧ g.point.callAct? = none

private theorem low_set {z : Strand SourcePt} (id : z.id = s)
    (low : z.frames.length ≤ x.frames.length ∨ ∃ g rest, z.frames = g :: rest ∧ g.point.callAct? = none) :
    Low s x (m.setStrand z) := by
  intro y hy
  obtain ⟨q, _, eq⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hy)
  split at eq
  · subst eq
    exact low
  · rename_i other
    subst eq
    exact absurd (beq_iff_eq.mpr ((foundId hy).trans id.symm)) other

private theorem low_same (strands : n.strands = a.strands) (hs : a.strand? s = some x) : Low s x n := by
  intro y hy
  rw [strand?_same strands, hs] at hy
  cases hy
  exact .inl (Nat.le_refl _)

section Controls

variable {accs : List Access} {eff e : List Effect}

private theorem low_returned {results : List Owned}
    (h : applyControl env m st f callers (.ret results) accs eff = .next n e) (id : st.id = s)
    (fr : x.frames = f :: callers) (strands : m.strands = a.strands) (hs : a.strand? s = some x) : Low s x n := by
  have size : x.frames.length = callers.length + 1 := by rw [fr]; rfl
  cases callers <;> simp only [applyControl] at h
  all_goals repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h
       exact low_same ((Machine.emit_strands _ _ _).trans strands) hs)
    | (cases h
       exact low_set id (.inl (Nat.zero_le _)))
    | (cases h
       exact low_set id (.inl (by rw [size]; exact Nat.le_succ _)))

private theorem low_control {ctl : Control SourcePt}
    (h : applyControl env m st f callers ctl accs eff = .next n e) (id : st.id = s)
    (fr : x.frames = f :: callers) (frames : st.frames = x.frames) (strands : m.strands = a.strands)
    (hs : a.strand? s = some x) (settled : ctl.Settled fun q => q.callAct? = none) (straight : ctl.Straight) :
    Low s x n := by
  have size : x.frames.length = callers.length + 1 := by rw [fr]; rfl
  have top : ∀ g : Frame SourcePt, (g :: callers).length ≤ x.frames.length := fun g => by
    rw [size]
    exact Nat.le_refl _
  have all : st.frames.length ≤ x.frames.length := by rw [frames]; exact Nat.le_refl _
  cases ctl with
  | goto next =>
    simp only [applyControl] at h
    cases h
    exact low_set id (.inl (top _))
  | call entry args dests resume =>
    simp only [applyControl] at h
    cases h
    exact low_set id (.inr ⟨_, _, rfl, settled.1⟩)
  | ret results => exact low_returned h id fr strands hs
  | tail entry args rel =>
    simp only [applyControl] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h
         exact low_set id (.inl (top _)))
  | start entry args dest next walk =>
    simp only [applyControl] at h
    cases h
    exact low_set id (.inl (top _))
  | join next =>
    simp only [applyControl] at h
    cases h
    exact low_set id (.inl (top _))
  | joinOne dest next =>
    simp only [applyControl] at h
    split at h
    · cases h
      exact low_set id (.inl (top _))
    · cases h
  | overlap members cells next => exact straight.elim
  | create kind walk v dest next =>
    simp only [applyControl] at h
    split at h
    · cases h
      exact low_set id (.inl (top _))
    · cases h
  | share o dest next =>
    simp only [applyControl] at h
    split at h
    · cases h
      exact low_set id (.inl (top _))
    · cases h
  | close handle dest next => exact settled.elim
  | scopeExit ends rel next =>
    simp only [applyControl] at h
    split at h
    · cases h
      exact low_set id (.inl (top _))
    · cases h
  | atomicBegin target header next =>
    simp only [applyControl] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h
         exact low_set id (.inl all))
  | atomicEnd next =>
    simp only [applyControl] at h
    split at h
    · cases h
      exact low_set id (.inl (top _))
    · cases h
  | host fn args waits dest writes next =>
    simp only [applyControl] at h
    split at h
    · split at h
      · cases h
      · cases h
        exact low_set id (.inl (top _))
    · split at h
      · cases h
      · split at h
        · cases h
          exact low_set id (.inl (top _))
        · cases h
  | input => exact settled.elim
  | endExecution fn args status dest =>
    simp only [applyControl] at h
    split at h
    · cases h
    · cases h
      exact low_same ((OwnStep.setCounts_strands _ _ _).trans ((Machine.emit_strands _ _ _).trans strands)) hs

end Controls

private theorem goto_length (z : Strand SourcePt) (next : SourcePt) :
    (z.goto next).frames.length = z.frames.length ∧ (z.goto next).id = z.id := by
  unfold Strand.goto
  split
  · rename_i eq
    exact ⟨by rw [eq]; rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

private theorem low_goto {z : Strand SourcePt} (id : z.id = s) (frames : z.frames = x.frames) (next : SourcePt) :
    Low s x (m.setStrand (z.goto next)) := by
  obtain ⟨size, same⟩ := goto_length z next
  exact low_set (same.trans id) (.inl (by rw [size, frames]; exact Nat.le_refl _))

/-! ## The launch -/

/-- Strand `s` begins a site's members from `a` to `n`: the frame `f0` of the
activation that reached the site, above the frames `callers`, executes the
site's row, whose members are `ms`. -/
structure LaunchStep (c : SiteCode) (env : Env) (a n : Machine SourcePt) (s : StrandId) (x : Strand SourcePt)
    (f0 : Frame SourcePt) (callers : List (Frame SourcePt)) (site : SourceSite) (fn : SourceFn)
    (ms : List (SourcePt × List (String × Held))) (cells : List Cell) (next : SourcePt) : Prop where
  running : a.strand? s = some x
  frames : x.frames = f0 :: callers
  ready : Ready a s f0
  plain : f0.point.callAct? = none
  outside : f0.point.inside = none
  home : f0.act.1 = f0.origin
  at_ : c.siteAt f0.point = some site
  form : site.form = .run
  made : Made c site
  row : execRow x.reach (Code.rowAt c f0.point f0.act) a.store [] = .ok a.store [] (.overlap ms cells next)
  points : ms.map Prod.fst = site.positions.map (site.entry f0.act)
  fn_ : c.base.source.fn? site.fn = some fn
  store : SameOn (AboveOrigin f0.origin) a.store n.store
  trace : ∃ new : List Event, n.trace = a.trace ++ new.toArray ∧
    ∀ e ∈ new, ∀ q ts b, e.kind = .refBind q ts b → ∃ d k y, q = .binding (f0.origin ++ [d], k) y
  after : ∃ d, ∀ y, n.strand? s = some y →
    y.frames = ReplayEffects.orderedFrames f0.origin d ms ++ { f0 with point := next } :: callers

/-- Beginning a site's members in order records no event. -/
private theorem inOrder_trace (o : StrandId) (site : Nat) : ∀ (es : List (SourcePt × List (String × Held)))
    (m : Machine SourcePt) (i : Nat), (inOrderMembers m o site i es).1.trace = m.trace
  | [], _, _ => rfl
  | (entry, args) :: rest, m, i => by
    rw [inOrderMembers_cons]
    exact (inOrder_trace o site rest _ (i + 1)).trans rfl

/-- The members of a site run in order are in activations of the origins below
the one that reached it. -/
private theorem inOrder_acts (o : StrandId) (site : Nat) : ∀ (es : List (SourcePt × List (String × Held)))
    (m : Machine SourcePt) (i : Nat), ∀ g ∈ (inOrderMembers m o site i es).2, ∃ d, g.act = (o ++ [d], 0)
  | [], _, _, _, mem => by cases mem
  | (entry, args) :: rest, m, i, g, mem => by
    rw [inOrderMembers_cons] at mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, rfl⟩
    · exact inOrder_acts o site rest _ (i + 1) g mem

private theorem launch_own {b : Started SiteCode} {last : Machine SourcePt} (known : SourceRowsTo b env last)
    (reach : Reaches b env (Machine.start b) a) (taken : StepTaken b env last a s) {e : List Effect}
    (h : stepStrand b env a s = .next n e) (none_ : NoneTaken n) (good : Good b.code a) (hs : a.strand? s = some x) :
    Low s x n ∨ ∃ f0 callers site fn ms cells next, LaunchStep b.code env a n s x f0 callers site fn ms cells next := by
  obtain ⟨live, ⟨st, hs', active⟩, room⟩ := stepStrand_next_shape h
  obtain rfl : x = st := Option.some.inj (hs.symm.trans hs')
  have id : x.id = s := foundId hs
  have stands := good.stands x (List.mem_of_find?_eq_some hs)
  have same : x.frames.length ≤ x.frames.length := Nat.le_refl _
  simp only [stepStrand, live, hs, active, room, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · rename_i p ps owes
    left
    cases p with
    | release q walk =>
      simp only [pendingStep] at h
      split at h
      · cases h
        exact low_set id (.inl same)
      · cases h
    | endOfLife o r =>
      simp only [pendingStep] at h
      split at h
      · cases h
        exact low_set id (.inl same)
      · cases h
    | drop act =>
      simp only [pendingStep] at h
      split at h
      · cases h
      · cases h
        exact low_set id (.inl same)
  · rename_i owes
    have owes : x.pending = [] := owes
    split at h
    · rename_i mode
      have mode : x.mode = .run := mode
      have whole := h
      simp only [rowStep] at h
      split at h
      · cases h
      · rename_i f callers fr
        have fr : x.frames = f :: callers := fr
        split at h
        · cases h
        · rename_i store evs ctl row
          have held := reached_bare reach
          have bareRow := (rowStep_bare b env (Machine.bare_members held)
            (st := { x with steps := x.steps + 1, completed := false }) (Machine.bare_strand (st := x) held hs) fr row).symm.trans whole
          replace h : ∃ M : Machine SourcePt, M.strands = a.strands ∧ M.store = store ∧
              (evs = [] → M.trace = a.trace) ∧
              applyControl env M { x with steps := x.steps + 1, completed := false } f callers ctl
                (RowEvent.accesses evs) (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) =
                  .next n e :=
            ⟨_, Machine.afterRow_strands _ _ _ _, Machine.afterRow_store _ _ _ _, fun silent => by
                unfold Machine.afterRow
                rw [ExitSeparate.noteClaims_trace]
                obtain ⟨new, eq, among⟩ := OtherSteps.emit_appends ({ a with store := store } : Machine SourcePt) x.id
                  (evs.map RowEvent.toEvKind)
                have none_ : new = [] := List.eq_nil_iff_forall_not_mem.mpr fun e he => by
                  have := among e he
                  rw [silent] at this
                  cases this
                refine eq.trans ?_
                rw [none_]
                simp, bareRow⟩
          obtain ⟨M, strands, stored, quiet, h⟩ := h
          have running : RunningFrame b env a s x f := ⟨reach, live, hs, owes, mode, callers, fr⟩
          cases caller : f.point.callAct? with
          | some act =>
            left
            rcases known.member taken running caller row with rfl | ⟨entry, args, g, rfl, plain, _⟩
            · exact low_returned h id fr strands hs
            · simp only [applyControl] at h
              cases h
              exact low_set id (.inr ⟨_, _, rfl, plain⟩)
          | none =>
            rcases known.plain taken running caller row with
              ⟨settled, straight⟩ | ⟨ms, cells, next, site, fn, last, target, rfl, at_, outside, gives⟩
            · exact .inl (low_control h id fr rfl strands hs settled straight)
            · right
              refine ⟨f, callers, site, fn, ms, cells, next, ?_⟩
              obtain ⟨finish, kept, silent, _⟩ := sourceSiteArguments b.code f.point site f.act x.reach a.store store [] evs
                ms cells next at_ gives.form row
              subst kept
              subst silent
              have some_ : ms ≠ [] := by
                intro empty
                have points := gives.points
                rw [empty] at points
                have no : site.positions = [] := List.map_eq_nil_iff.mp points.symm
                have final := gives.final
                rw [no] at final
                cases final
              simp only [applyControl] at h
              split at h
              · exfalso
                cases h
                obtain ⟨w, hw, taken⟩ := startMembers_taken x.id f.origin (M.counts f.origin).sites cells x.reach some_
                  (M.setCounts f.origin { M.counts f.origin with sites := (M.counts f.origin).sites + 1 }) 0
                have not := none_ w hw
                rw [taken] at not
                cases not
              · cases h
                refine ⟨hs, fr, ⟨live, x, hs, active, owes, mode, callers, fr⟩, caller, outside,
                  stands.homed f (by rw [fr]; exact List.mem_cons_self), at_, gives.form, gives.made, row, gives.points, gives.fn, ?_, ?_, ?_⟩
                · rw [ReplayEffects.setStrand_store, Machine.noteLaunch_store, Machine.emit_store]
                  refine SameOn.trans ?_ (inOrder_same f.origin _ ms _ 0)
                  rw [ReplayEffects.setCounts_store, stored]
                  exact SameOn.refl _
                · refine Exists.imp (fun new made => ⟨made.1.trans ?_, fun e he q ts b kind => ?_⟩)
                    (OtherSteps.emit_appends _ _ _)
                  · have among := made.2 e he
                    rw [kind] at among
                    obtain ⟨⟨g, _, args⟩, pair, bound⟩ := List.mem_flatMap.mp among
                    obtain ⟨d, act⟩ := inOrder_acts _ _ _ _ _ g (List.of_mem_zip pair).1
                    obtain ⟨⟨y, v⟩, _, made'⟩ := List.mem_filterMap.mp bound
                    obtain ⟨us, _, eq⟩ := Option.map_eq_some_iff.mp made'
                    cases eq
                    exact ⟨d, 0, y, by rw [← act]⟩
                  · rw [inOrder_trace]
                    exact congrArg (· ++ new.toArray) (quiet rfl)
                · refine ⟨((M.setCounts f.origin { M.counts f.origin with
                      sites := (M.counts f.origin).sites + 1 }).counts f.origin).started, fun y hy => ?_⟩
                  have found : ∀ {u : Machine SourcePt} {z : Strand SourcePt}, (u.setStrand z).strand? s = some y →
                      u.strands = a.strands → z.id = s → y = z := by
                    intro u z hy sameb idz
                    rw [strand?_setStrand_self u idz ((strand?_same sameb s).trans hs)] at hy
                    exact (Option.some.inj hy).symm
                  have eq := found hy (by
                    rw [Machine.noteLaunch_strands, Machine.emit_strands, OwnStep.inOrderMembers_strands,
                      OwnStep.setCounts_strands, strands]) id
                  rw [eq]
                  exact congrArg (· ++ { f with point := next } :: callers)
                    (ReplayEffects.inOrder_frames f.origin _ ms _ 0)
    · rename_i ids cells next eq
      left
      split at h
      · cases h
      · split at h
        · split at h
          · cases h
            refine low_goto ?_ ?_ _ <;> first | exact id | rfl
          · cases h
        · cases h
    · rename_i k dest writes next made eq
      left
      cases made with
      | none => cases h
      | some v =>
        try dsimp only at h
        split at h
        · cases h
          refine low_goto ?_ ?_ _ <;> first | exact id | rfl
        · cases h
    · left
      simp only [atomicStep] at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h
           exact low_set id (.inl same))
        | (cases h
           refine low_goto ?_ ?_ _ <;> first | exact id | rfl)

/-- An arrival at a member's entry above more frames than the strand had is the
launch of its site. -/
theorem launched_at {b : Started SiteCode} {last : Machine SourcePt} (known : SourceRowsTo b env last)
    (reach : Reaches b env (Machine.start b) a) {src : StepSource} (step : stepAt b env a src = some n)
    (onward : Reaches b env n last) (none_ : NoneTaken n) {arr : StepArrival SourcePt}
    (mem : arr ∈ stepArrivals a n) (enter : arr.how = .enter) (member : arr.frame.point.callAct?.isSome = true) :
    ∃ x f0 callers site fn ms cells next,
      LaunchStep b.code env a n arr.strand x f0 callers site fn ms cells next := by
  have reach' := reach.tail step
  have noneBefore : NoneTaken a := fun w hw => none_ w (members_of_reaches reach ((Reaches.refl a).tail step) hw)
  have was := good known reach (.step a n last src step onward) noneBefore
  have now := good known reach' onward none_
  obtain ⟨act, called⟩ := Option.isSome_iff_exists.mp member
  obtain ⟨live, y, hy, id, _, _, mode, rest, frames⟩ := mem_stepArrivals mem
  have found : n.strand? arr.strand = some y := by
    rw [← id]
    exact strand?_of_nodup (strandIds_nodup reach') hy
  have stack := (now.stands y hy).stack
  rw [frames] at stack
  obtain ⟨below, others, under, _⟩ := (parts stack).1 act called
  -- The strand is an old one, and has more frames than it had.
  obtain ⟨x, hx, more⟩ : ∃ x, a.strand? arr.strand = some x ∧ x.frames.length < y.frames.length := by
    unfold stepArrivals at mem
    rw [ite_eq_right (by simp [live])] at mem
    obtain ⟨y', hy', made⟩ := List.mem_filterMap.mp mem
    have same : y' = y := by
      have id' : y'.id = arr.strand := by
        repeat' split at made
        all_goals first
          | (cases made; done)
          | (cases made; rfl)
      have found' := strand?_of_nodup (strandIds_nodup reach') hy'
      rw [id', found] at found'
      exact (Option.some.inj found').symm
    subst same
    split at made
    · cases made
    · split at made
      · rename_i g rest' _ frames'
        split at made
        · rename_i fresh
          exfalso
          have fresh : a.strand? y'.id = none := fresh
          rw [id] at fresh
          have inv : Inv a := inv_reaches reach (inv_start b)
          have all := everyone reach
          rcases moved inv all step with over | ⟨x, z, hx, mv⟩
          · subst over
            have := terminate_ended step
            rw [live] at this
            cases this
          · have other : arr.strand ≠ src.concerns := by
              intro eq
              rw [eq, hx] at fresh
              cases fresh
            rcases mv.others arr.strand y' other found with old | ⟨begun, _⟩
            · rw [fresh] at old
              cases old
            · obtain ⟨p, one⟩ := begun.frames
              rw [frames] at one
              have := (List.cons.inj one).2
              rw [under] at this
              cases this
        · rename_i x old
          have old : a.strand? y'.id = some x := old
          rw [id] at old
          refine ⟨x, old, ?_⟩
          split at made
          · cases made
          · split at made
            · rename_i f1 callers' framesx
              cases made
              rw [framesx, frames']
              have enter : (if rest'.length == callers'.length then ArriveBy.transfer
                else if rest'.length > callers'.length then .enter else .back) = .enter := enter
              split at enter
              · cases enter
              · split at enter
                · rename_i longer
                  exact Nat.succ_lt_succ longer
                · cases enter
            · cases made
      · cases made
  -- It is the strand the step concerns, for a step keeps the others' records.
  have mine : src.concerns = arr.strand := by
    by_cases here : src.concerns = arr.strand
    · exact here
    · exfalso
      have kept : n.strand? arr.strand = a.strand? arr.strand := by
        by_cases same : n.strand? arr.strand = a.strand? arr.strand
        · exact same
        · have := ((frameRecords (Started SiteCode) SourcePt b env a n src reach step).started (Ne.symm here) same found).1
          rw [hx] at this
          cases this
      rw [found, hx] at kept
      cases kept
      omega
  cases src with
  | terminate =>
    have := terminate_ended step
    rw [live] at this
    cases this
  | host t =>
    exfalso
    obtain rfl : t = arr.strand := mine
    obtain ⟨z, k, dest, writes, next, v, hz, _, u, strands, same⟩ := produced_record (host_produces step)
    have named : z.id = arr.strand := foundId hz
    have after := (strand?_same same arr.strand).trans
      (strand?_setStrand_self u (st := { z with mode := .host k dest writes next (some v) }) named
        ((strand?_same strands arr.strand).trans hz))
    have now_ : y.frames = z.frames := by
      have eq := Option.some.inj (found.symm.trans after)
      subst eq
      rfl
    have then_ : x.frames = z.frames := congrArg Strand.frames (Option.some.inj (hx.symm.trans hz))
    rw [now_, then_] at more
    exact Nat.lt_irrefl _ more
  | strand t =>
    obtain rfl : t = arr.strand := mine
    have by_ : stepBy b env a arr.strand = some n := step
    have taken : StepTaken b env last a arr.strand := ⟨reach, n, by_, onward⟩
    obtain ⟨n', e, next⟩ := stepBy_next by_
    simp only [stepBy, next] at by_
    split at by_
    · cases by_
      rcases launch_own known reach taken next none_ was hx with low | ⟨f0, callers, site, fn, ms, cells, next', launch⟩
      · rcases low y found with no | ⟨g, rest', eq, plain⟩
        · omega
        · rw [frames] at eq
          rw [(List.cons.inj eq).1, plain] at called
          cases called
      · exact ⟨x, f0, callers, site, fn, ms, cells, next', launch.running, launch.frames, launch.ready, launch.plain,
          launch.outside,
          launch.home, launch.at_, launch.form, launch.made, launch.row, launch.points, launch.fn_, launch.store, launch.trace, launch.after⟩
    · cases by_

end MemberStacks
end DescribeProof
end Kernel
