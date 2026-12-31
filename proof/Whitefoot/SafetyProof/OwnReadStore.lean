module

public import Whitefoot.OwnProofs.MemberLaunch
public import Whitefoot.ConcurrencyProof.MemberLineage.Advance
public import Whitefoot.DescribeProof.MemberFrames
public import Whitefoot.SourceCopies
public import Whitefoot.ConcurrencyProof.PlainPoints
public import Whitefoot.SourceSitesFormed
public import Whitefoot.DescribeProof.PassedRows
public import Whitefoot.DescribeProof.Prefix
public import Whitefoot.SafetyProof.PrefixInduction

/-! # Source stores along prefixes that read their own activations

The first nonempty ordered launch would give a new top whose reading
activation differs. Preserve the point invariant through the entire stack
before projecting the store. -/

@[expose] public section


namespace Kernel.DescribeProof.MemberStacks

open FrameStep Lineage StrandOrigins EndOf StepWalk ReadyArrivalsProof RowReasons SourceJoins

variable {b : Started SiteCode} {env : Env} {last : Machine SourcePt} {ty : SourceTyping}

def ReadsHere (b : Started SiteCode) (env : Env) (last : Machine SourcePt) :=
  ∀ u, PassesThrough b env last u → ∀ s st f, RunningFrame b env u s st f → f.readAct = f.act

private theorem noFirst {m : Machine SourcePt} {s : StrandId} {st : Strand SourcePt}
    {f : Frame SourcePt} {fs : List (Frame SourcePt)} {store : Store} {events : List RowEvent}
    {e : SourcePt × List (String × Held)} {es : List (SourcePt × List (String × Held))}
    {cells : List Cell} {next : SourcePt}
    (limit : NoneTaken last) (live : last.ended = none) (own : ReadsHere b env last)
    (taken : StepTaken b env last m s) (running : RunningFrame b env m s st f)
    (fr : st.frames = f :: fs) (home : f.act.1 = f.origin)
    (row : execRow st.reach (Code.rowAt b f.point f.act) m.store [] =
      .ok store events (.overlap (e :: es) cells next)) (reads : ∀ a, PointReading.act e.1 a = f.act) : False := by
  obtain ⟨reach, n, step, rest⟩ := taken
  obtain ⟨_, here, lookup, pending, mode, _⟩ := running
  have id_ := Lineage.foundId lookup
  subst s
  obtain ⟨_, _, ok⟩ := stepBy_next step
  obtain ⟨_, ⟨y, found, active⟩, room⟩ := stepStrand_next_shape ok
  have eq : y = st := Option.some.inj (found.symm.trans lookup)
  subst y
  have launch : Launch.Running b env m st f fs store events (.overlap (e :: es) cells next) :=
    ⟨here, lookup, active, room, pending, mode, fr, row⟩
  have reached := reach.tail (s := .strand st.id) step
  have noneN : NoneTaken n := fun x hx => limit x (members_of_reaches reached rest hx)
  have choice := ((InOrder.launch_choice launch step rfl).mp noneN).2
  have after := (Launch.orderedLaunch (Launch.reachedValid reach) launch choice step).2
  have same := own n ⟨reached, rest⟩ st.id _ (Launch.childFrame f.origin (m.counts f.origin).started e)
    ⟨reached, Lineage.openOfReaches rest live, after, pending, mode, _, rfl⟩
  have bad : f.act.1 = f.origin ++ [(m.counts f.origin).started] :=
    congrArg Prod.fst ((reads (f.origin ++ [(m.counts f.origin).started], 0)).symm.trans same)
  rw [home] at bad
  have len := congrArg List.length bad
  simp at len

private theorem next_base (w : MemberAt) (q : SourcePt) (a : ActId) : PointReading.act (w.next q) a = w.base := by
  unfold MemberAt.next
  split
  · split <;> rfl
  · rfl

private theorem firstReads (prm : RowParams) (src : Source) (s : SourceSite) (pt : SourcePt) (act : ActId)
    (outside : pt.inside = none) :
    RowFinishes (fun ctl => match ctl with
      | .overlap es _ next => next.caller = none ∧ ∀ e ∈ es, ∀ a, PointReading.act e.1 a = act
      | _ => True) (siteRow prm src s pt act) := by
  unfold siteRow
  rw [outside]
  split
  · exact .outside _
  · split
    · split
      · split
        · exact .outside _
        · rename_i ms launch
          split
          · exact .outside _
          · refine .finish _ ⟨rfl, fun e mem => ?_⟩
            obtain ⟨_, _, made⟩ := SourceCopies.mapM_ok_mem launch e mem
            unfold siteMember at made
            repeat' split at made
            all_goals first
              | (cases made; done)
              | (cases made; intro a; rfl)
              | (cases made; intro a; exact next_base _ _ a)
      · exact readRefs_finishes _ (fun _ => .finish _ True.intro) _ _
    · split
      · refine .finish _ ⟨rfl, fun e mem => ?_⟩
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
        exact next_base _ _
      · exact .outside _

private theorem outsideOfBare {c : SiteCode} {pt : SourcePt} (h : Bare c pt) : pt.inside = none := by
  rcases h with plain | ⟨_, _, role, _⟩
  · simp only [SourcePt.inside, plain]
  · simp only [SourcePt.inside, role]

private theorem bareKept
    (accepts : sourceRejections b.code.base.params b.code.base.source ty = []) (formed : SitesFormed b.code)
    (texts : ReaderTexts b.code.base.params b.code.base.source)
    (once : ty.SettlesAsRows b.code.base.params b.code.base.source)
    (limit : NoneTaken last) (live : last.ended = none) (own : ReadsHere b env last) :
    Keeps (fun g _ => Bare b.code g.point) b env last where
  same := by
    intro g g' below _ point h
    change Bare b.code g'.point
    rw [point]
    exact h
  entry := by
    intro g below pt
    change Bare b.code g.point
    rw [pt]
    exact Or.inl b.code.entry_caller
  rows := by
    intro m s st f callers store events ctl taken running fr home point row
    change Bare b.code f.point at point
    have free : ∀ q, Bare b.code q → BeginsAny (fun g _ => Bare b.code g.point) q := by
      intro q h g below eq
      change Bare b.code g.point
      rw [eq]
      exact h
    cases site : b.code.siteAt f.point with
    | some site' =>
      have at_ : (Code.rowAt b f.point f.act : Row SourcePt) =
          siteRow b.code.base.params b.code.base.source site' f.point f.act := by
        show b.code.rowAt f.point f.act = _
        simp only [SiteCode.rowAt, site]
      have ran := row
      rw [at_] at row
      have outside := outsideOfBare point
      rcases own_execRow_finishes _ (siteRow_controls site f.act) row with ⟨ms, cells, next, rfl⟩ | ⟨refs, rfl, there⟩
      · obtain ⟨plain, reads⟩ := own_execRow_finishes _ (firstReads _ _ _ _ _ outside) row
        cases ms with
        | cons e es => exact (noFirst limit live own taken running fr home ran (reads e List.mem_cons_self)).elim
        | nil =>
          exact .inr ⟨[], cells, next, rfl, fun _ _ _ g _ eq => free next (.inl plain) g callers eq,
            fun _ g _ eq rest => ⟨free next (.inl plain) g callers eq, rest⟩⟩
      · rw [outside] at there ⊢
        exact .inl (fun _ _ _ g _ eq => free _ (.inr ⟨_, refs, rfl, there⟩) g callers eq)
    | none =>
      have settle := siteCode_rowsSettle (c := b) accepts formed (sitesFollow_of_formed formed) texts once
      have good : b.code.Good f.point := by
        obtain ⟨reach, _, found, _, _, _, frames⟩ := running
        exact (SourceStops.settled settle reach st (List.mem_of_find?_eq_some found)).1 f
          (by rw [frames]; exact List.mem_cons_self)
      have straight : ctl.Straight := by
        rcases b.code.rowAt_straight f.point f.act with straight | ⟨_, launched, _⟩
        · exact own_execRow_finishes st.reach straight row
        · rw [site] at launched
          cases launched
      have role : f.point.caller = none := by
        rcases point with plain | ⟨_, _, _, launched⟩
        · exact plain
        · rw [site] at launched
          cases launched
      have at_ : (Code.rowAt b f.point f.act : Row SourcePt) = b.code.plainRow f.point f.act := by
        show b.code.rowAt f.point f.act = _
        simp only [SiteCode.rowAt, site, role]
      rw [at_] at row
      have ends := (plainRow_ends texts role (fun _ _ _ fn info rows =>
        rows_stand accepts texts once (good_steady good role) fn info rows) f.act).exec row
      exact .inl (leads_of_settled ends straight free fun q bare _ _ _ g _ eq => free q bare g callers eq)

theorem storeAtOwnReads
    (accepts : sourceRejections b.code.base.params b.code.base.source ty = []) (formed : SitesFormed b.code)
    (texts : ReaderTexts b.code.base.params b.code.base.source)
    (once : ty.SettlesAsRows b.code.base.params b.code.base.source)
    (reach : Reaches b env (Machine.start b) last)
    (limit : NoneTaken last) (live : last.ended = none) (own : ReadsHere b env last) :
    (last.asStatements b.code).store = last.store := by
  have h := goodFor (bareKept accepts formed texts once limit live own) reach (.refl _) limit
  have plain : ∀ st ∈ last.strands, ∀ f ∈ st.frames, f.point.inside = none := by
    intro st mem f hf
    obtain ⟨pre, post, eq⟩ := List.append_of_mem hf
    have suffix : f :: post <:+ st.frames := ⟨pre, eq.symm⟩
    exact outsideOfBare (c := b.code) (Stacked.suffix suffix (h.stands st mem).stack).1
  unfold Machine.asStatements
  split
  · rfl
  · rw [Machine.asSource_plain plain]

#print axioms storeAtOwnReads

end Kernel.DescribeProof.MemberStacks
