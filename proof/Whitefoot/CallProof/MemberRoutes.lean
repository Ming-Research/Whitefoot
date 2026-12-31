module

public import Whitefoot.CallProof.MemberHolderLayers
public import Whitefoot.CallProof.MemberHolderStates

/-! # A borrowed route keeps out of a separate member's objects [EXEC-4, PAR-1]

A strand can use a frozen value whose handles only its callers read. The route
that keeps the value alive cannot pass through an object that a separate
member created. Each inner handle would lie in another object of that member,
and the outermost would lie in a binding or a state that the member wrote.
The strand's own context, its holding of the state, or the views around it
exclude that holder.
-/

@[expose] public section


namespace Kernel.CallProof

variable {T K Q : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
  {prog : Prog T K} {c : Started SiteCode} {env : Env} {r : Realization T SourcePt}
  {J : Judges Q} {view : LaunchReading SourcePt Q T}
  {ms : Nat → Machine SourcePt} {p t n j : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
  {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
  {y v s : StrandId} {k l : MemberKey} {o : ObjId} {q : Place} {D : Denotes Q}

/-- Where two sibling members enclose the two sides, the layers at their
launch exclude a holder that the other side wrote. -/
theorem MemberInputs.layered_apart (I : MemberInputs c env r J view ms p)
    (run : RunTo c env ms p) {before last} (cut : TraceCut (ms p) before last)
    (lt : t < p) (acts : ActsAt ms t s)
    (history : EarlierWrites prog c r env ms p t n (Layers c env view ms p))
    (V : MemberLaunch c env ms p j st g members cells next v l) (free : ¬ Race (ms j).trace)
    {x : Strand SourcePt} (look : (ms t).strand? s = some x)
    (reads : ReadsPath c env (physical c view.views (launchDenotes view)) ms p D)
    (layers : FrozenBorrow.Order.Layers c env (viewsAt c view.views (ms p)) D (ms p) ((ms t).originOf s) q)
    {b w : StrandId} (pair : HeldLive.Siblings (ms t) b w) (bv : b <+: v) (ws : w <+: s)
    (stored : StoredBy ms j t v q) : False := by
  have reach := run.started (Nat.le_of_lt lt)
  obtain ⟨i, _, _, _, _, _, kb, kw, B, W, diff, it, clear, old⟩ := stored.fork run lt V free pair bv
  have ne : kw.index ≠ kb.index := fun eq => diff (by rw [B.id, W.id, eq])
  have mb := members_of_reaches (run.started B.begins.lt)
    (run.reaches B.begins.lt (Nat.le_refl _)) B.begins.listed
  have mw := members_of_reaches (run.started W.begins.lt)
    (run.reaches W.begins.lt (Nat.le_refl _)) W.begins.listed
  obtain ⟨site, occurs, left, right⟩ := LaunchAccesses.sharedLaunch (run.started (Nat.le_refl _))
    mw mb W.begins.taken B.begins.taken (W.origin.trans B.origin.symm) (W.count.trans B.count.symm)
  have above : w <+: (ms t).originOf s := ov_prefix_trans ws (MemberBeside.ownerOf reach look).under
  rcases layers site w b kw kb occurs left right ne mw mb above with ⟨a, cover, over⟩ | own | far
  · exact I.holder_apart run cut lt acts history W B diff ws clear (reads.listed W run clear cover) over old
  · exact stored.not_own run lt history V free pair bv own
  rcases old with own | ⟨u, m, z, h, d, iu, ut, bz, made, kind, cov⟩
  · exact far.externalRoot own
  have write : d.writes = true := by simp [Access.writes, kind]
  have named : ¬ OwnRelease (ms u) z d := fun h => by cases kind.symm.trans h.1
  have actual := ((history u m (.inl ut) z h d made write named).2 _ _ _ _ _ _ _ _ B iu clear bz).actual
  rcases actual.ofWrite write with own | ⟨_, e, mem, external, mode, hit⟩
  · apply far.externalRoot
    rw [← (ov_covers_iff.mp cov).1]
    exact own
  obtain ⟨place, named', away⟩ := far.apart e (by rw [B.view run clear]; exact mem) external (mode write)
  rcases hit with unknown | ⟨place', found, eq, selected, over⟩
  · cases unknown.symm.trans named'
  cases Option.some.inj (eq.symm.trans named')
  have bad := away found (by rw [reads _ _ _ _ _ _ _ _ B clear]; exact selected)
  simp [Place.overlaps, ov_covers_trans over cov] at bad

/-- A route by which strand `s` keeps `o` goes through no object of a member
that is separate from the strand. -/
theorem MemberInputs.route_apart (I : MemberInputs c env r J view ms p)
    (run : RunTo c env ms p) {before last} (cut : TraceCut (ms p) before last)
    (end_ : MemberEndpoint c env J view (ms p)) (jt : j < t) (lt : t < p) (acts : ActsAt ms t s)
    (history : EarlierWrites prog c r env ms p t n (Layers c env view ms p))
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (V : MemberLaunch c env ms p j st g members cells next v l) (free : ¬ Race (ms j).trace)
    (busy : ∃ z, (ms t).strand? y = some z ∧ z.completed = false) (holders : HoldersUnder ms j t v)
    {x : Strand SourcePt} (look : (ms t).strand? s = some x) (out : ¬ v <+: s)
    (separate : MemberBeside.Separated (ms t) v s)
    (reads : ReadsPath c env (physical c view.views (launchDenotes view)) ms p D)
    (route : FrozenBorrow.Order.Supported c env (viewsAt c view.views (ms p)) D (ms p) (ms t) s o) :
    ¬ v <+: o.1 := by
  have le := Nat.le_of_lt lt
  have reach := run.started le
  obtain ⟨z, found, active⟩ := busy
  obtain ⟨ls, ⟨⟨path, links⟩, holding, origin⟩, layers⟩ := route
  have base : ∀ a ∈ ls, ((∃ act name, a.place.root = .binding act name) ∨ ∃ u, a.place.root = .state u) →
      StoredBy ms j t v a.place → False := by
    intro a mem kind stored
    rcases separate with ⟨d, _, ctx, apart⟩ | ⟨b, w, pair, bv, ws⟩
    case inr => exact I.layered_apart run cut lt acts history V free look reads (layers a mem kind) pair bv ws stored
    rcases kind with ⟨act, name, root⟩ | ⟨u, root⟩
    · exact apart ((stored.context_binding I end_ run jt lt V ctx root).trans
        ((origin a mem).localRoot act name root d ctx).symm)
    obtain ⟨x', here, running, held⟩ := holding a mem u root
    have group := (V.context_at run jt lt ctx).trans (L.context_at run jt lt ctx).symm
    rcases stored.state end_ run L V jt lt found root with own | mine
    · have pass : PassesThrough c env (ms p) (ms t) := ⟨reach, run.reaches le (Nat.le_refl _)⟩
      obtain ⟨h, hh, has, under⟩ := MemberStands.holderUnder reach _ x' (Nat.lt_succ_self _)
        (List.mem_of_find?_eq_some here) running u held
      obtain ⟨_, there, alive⟩ := HeldLive.All.passed I.counted pass h hh u (.inl has)
      have above : v <+: h.id := holders u own (HandleOrder.live_of_there there alive) (.statement h.id)
        (HandleSteps.statement_iff.mpr
          ⟨h, strand?_of_nodup (FrameReach.struct_reaches reach).nd hh, .inl has⟩)
      have below := under.pre (StrandTrace.logged reach)
      rw [Lineage.foundId here] at below
      exact out (ov_prefix_trans above below)
    · have side := holders_beside reach (List.mem_of_find?_eq_some found) (List.mem_of_find?_eq_some here)
        active running mine held ctx
      rw [Lineage.foundId found, Lineage.foundId here] at side
      exact apart (group.trans side)
  have each : ∀ a ∈ ls, v <+: a.obj.1 → StoredBy ms j t v a.place := fun a mem own =>
    holders a.obj own (links a mem).2 (.place a.place) (decide_eq_true (links a mem).1)
  clear layers origin holding links
  induction path with
  | first a kind => exact fun own => base a List.mem_cons_self kind (each a List.mem_cons_self own)
  | inner a _ root ih =>
    intro own
    exact ih (fun b mem => base b (List.mem_cons_of_mem _ mem)) (fun b mem => each b (List.mem_cons_of_mem _ mem))
      ((each a List.mem_cons_self own).frozen history V free root)

#print axioms MemberInputs.route_apart

end Kernel.CallProof
