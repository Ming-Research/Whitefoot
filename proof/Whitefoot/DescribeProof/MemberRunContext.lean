module

public import Whitefoot.DescribeProof.MemberRunOrder
public import Whitefoot.ConcurrencyProof.MemberLineage.Controls
public import Whitefoot.ConcurrencyProof.MemberLineage.Paths
public import Whitefoot.ConcurrencyProof.MemberLineage.Schedule
public import Whitefoot.ConcurrencyProof.MemberOrdinaryControl

/-!
# The strand of an entry selection

Without taken launches every strand is a context. Apply the ordinary
reference invariant at the first arrival, before following the caller
stack forward. The target can name a waiting member's physical slot.
-/

@[expose] public section


namespace Kernel.DescribeProof.MemberStacks

variable {b : Started SiteCode} {env : Env} {m u z : Machine SourcePt}
  {s : StrandId} {x y : Strand SourcePt} {f g : Frame SourcePt}
  {a d : ActId} {n : String}

private theorem contextOf {last : Machine SourcePt} (state : Lineage.State b env last m)
    (ordered : NoneTaken m) (get : m.strand? x.id = some x) : x.member = false := by
  apply Bool.eq_false_iff.mpr
  intro member
  obtain ⟨k, mem, taken⟩ := state.marked x get member
  exact Bool.noConfusion ((ordered _ mem).symm.trans taken)

theorem allContexts (reach : Reaches b env (Machine.start b) m)
    (rows : RowsStayLocalIn b env m) (live : m.ended = none) (ordered : NoneTaken m) :
    ∀ st ∈ m.strands, IsContext m st.id := by
  have steps : Lineage.Preserves b env m := by
    apply Lineage.preservesOfRows rows live
    intro t v st turn mode pending run
    have free := contextOf turn.state (ordered.before turn.before (turn.follow turn.after)) turn.get
    exact turn.rowWithWait rows (fun _ _ _ _ _ _ _ _ => free)
      (Lineage.controls b env live) mode pending run
  intro st mem
  have get := strand?_of_nodup (FrameReach.struct_reaches reach).nd mem
  exact ⟨st, get, contextOf (steps.state ⟨reach, .refl _⟩) ordered get⟩

theorem sameStrand (reach : Reaches b env (Machine.start b) m)
    (rows : RowsStayLocalIn b env m) (live : m.ended = none) (ordered : NoneTaken m)
    (hx : x ∈ m.strands) (hf : f ∈ x.frames) (hy : y ∈ m.strands) (hg : g ∈ y.frames)
    {v : Held} {q : Place} {name : String}
    (get : m.store.root? (.binding f.act name) = some v)
    (mem : q ∈ v.places) (root : q.root = .binding g.act n) : x = y := by
  have state := Ordinary.stateAlong
    (Ordinary.advancesLocal (siteCode_startArgsAreValues b.code) rows live) ⟨reach, .refl _⟩
  have fx := (state.strands x hx).frames f hf
  have gy := (state.strands y hy).frames g hg
  obtain ⟨_, _, eq, loc⟩ := state.refs.get get q mem
  cases eq
  have both := loc g.act n root
  rw [fx.act, gy.act] at both
  have same := fx.same.trans (both.trans gy.same.symm)
  have contexts := allContexts reach rows live ordered
  have xy := (same x.id (contexts x hx)).mp (List.prefix_refl _)
  have yx := (same y.id (contexts y hy)).mpr (List.prefix_refl _)
  exact SerialSites.nodup_inj (FrameReach.struct_reaches reach).nd x hx y hy
    (xy.eq_of_length (Nat.le_antisymm xy.length_le yx.length_le))

private theorem mappedFrame (h : Located b.code m) (hx : x ∈ m.strands)
    (hd : d ∈ x.frames.map Frame.act)
    (eq : viewNames m.running (.binding d n) = .binding a n) : a ∈ x.frames.map Frame.act := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hd
  have family : Family m (reaching k.point.inside k.act) k.act := ⟨x, hx, k, hk, rfl, rfl⟩
  obtain ⟨y, hy, t, ht, act, base⟩ := h.mapsFamily family eq
  obtain ⟨i, hi, left, _⟩ := (locations (h.stack x hx) hk).1
  obtain ⟨j, hj, right, _⟩ := (locations (h.stack y hy) ht).1
  have same := (h.inv.apart x hx y hy _ (owned_frame hi)).1 _ (owned_frame hj)
    (congrArg Prod.fst (left.trans (right.trans base).symm))
  cases SerialSites.nodup_inj h.inv.nd x hx y hy same
  exact List.mem_map.mpr ⟨t, ht, act⟩

theorem entryPlace (reach : Reaches b env (Machine.start b) m)
    (rows : RowsStayLocalIn b env m) (ordered : NoneTaken m) (h : Located b.code m)
    (ready : Ready m s f) {v : Held} {q : Place} {name : String}
    (get : m.store.root? (.binding f.act name) = some v) (mem : q ∈ v.places)
    (root : q.root = .binding d n) (ne : d ≠ f.act)
    (eq : viewNames m.running (.binding d n) = .binding a n) :
    FrameReach.Settled b m a ∨ ∀ y, m.strand? s = some y → a ∈ y.frames.map Frame.act := by
  obtain ⟨live, st, look, _, pending, _, fs, head⟩ := ready
  have hx := List.mem_of_find?_eq_some look
  have top : f ∈ st.frames := by rw [head]; exact List.mem_cons_self
  have sub : (f.act, f.children) :: fs.map FrameReach.key <:+ FrameReach.keys st := by
    rw [FrameReach.keys, head]
    exact List.suffix_refl _
  have vis := (FrameReach.refs_reaches rows reach).bind s st _ _ _ name v look sub get q mem d n root
  rcases vis with gone | self | ⟨t, j, always⟩ | ⟨y, lookup, _, drop⟩
  · have fixed : viewNames m.running (.binding d n) = .binding d n := by
      rcases gone with lent | ended
      · exact h.unframed (lentOutside reach lent) n
      exact h.absent ended.2 n
    cases (Root.binding.inj (fixed.symm.trans eq)).1
    exact .inl gone
  · exact (ne self).elim
  · obtain ⟨y, ks, tail, found, suffix, _, _⟩ := always m (.refl _)
    have hy := List.mem_of_find?_eq_some found
    obtain ⟨g, hg, key⟩ := List.mem_map.mp (show (d, ks) ∈ y.frames.map FrameReach.key from
      suffix.subset List.mem_cons_self)
    have act : g.act = d := congrArg Prod.fst key
    have same := sameStrand (n := n) reach rows live ordered hx top hy hg get mem (by rw [act]; exact root)
    subst y
    right
    intro w lookup
    cases look.symm.trans lookup
    exact mappedFrame (b := b) h hx (List.mem_map.mpr ⟨g, hg, act⟩) eq
  · cases look.symm.trans lookup
    rw [pending] at drop
    cases drop

private theorem settledLater (reach : Reaches b env (Machine.start b) z)
    (path : Reaches b env z m) (old : FrameReach.Settled b z a) : FrameReach.Settled b m a := by
  induction path with
  | refl => exact old
  | step z t m from_ step _ ih =>
    exact ih (reach.tail step) (FrameReach.gone_stays (FrameReach.struct_reaches reach).inv step old)

/-- Follow the actual argument across an ordinary frame's lifetime.
Its source slot may have been exchanged at entry and its contents
may have changed since then. -/
theorem InScope.freshEntry {src : StepSource} {q : Place} {name : String}
    (reach : Reaches b env (Machine.start b) u)
    (step : stepAt b env u src = some z) (path : Reaches b env z m)
    (here : Located b.code m) (there : Located b.code z)
    (rows : RowsStayLocalIn b env m) (ordered : NoneTaken m)
    (ready : Ready m s g) (atEntry : Ready z s f)
    (same : f.act = g.readAct) (ordinary : g.point.callAct? = none)
    (plain : f.point.inside = none) (act : f.readAct = f.act)
    (fresh : ¬ FrameStep.Allocated u f.act)
    (selected : PhysicalSelection z f.readAct name q) (root : q.root = .binding a n)
    (fn : SourceFn) (p : SPos) (pi : PosInfo) : InScope m g fn p pi a n := by
  have before := MemberRestriction.localRows path rows
  have entry := reach.tail step
  obtain ⟨ne, d, place, v, eq, bound, target, mem, get, _⟩ :=
    entrySelection reach step before there atEntry plain act fresh selected root
  rcases entryPlace entry before (ordered.before entry path) there atEntry get mem target
      (fun e => fresh (e ▸ bound)) eq with gone | caller
  · exact InScope.settled here (entry.trans path) rows (settledLater entry path gone) g fn p pi n
  exact InScope.fromEntry here entry path rows ready atEntry same ordinary caller ne fn p pi n

#print axioms InScope.freshEntry
#print axioms allContexts
#print axioms entryPlace

end Kernel.DescribeProof.MemberStacks
