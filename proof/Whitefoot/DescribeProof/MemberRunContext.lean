module

public import Whitefoot.DescribeProof.MemberRunOrder
public import Whitefoot.DescribeProof.JoinStarts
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
    (Ordinary.advancesLocal (c := b) (siteCode_startArgsAreValues b.code) rows live) ⟨reach, .refl _⟩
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

open ReadyArrivalsProof

/-- A self-reference at a delayed first arrival requires an earlier row
on this same strand with the activation already on its stack. Pending
releases after a tail transfer cannot supply it. The step that stored the
reference changed the slot. -/
theorem selfRow {prior : ReadOrigins.History} {q : Place} {name : String}
    (ex : Execution b env (z :: prior)) (rows : RowsStayLocalIn b env z)
    (ordered : NoneTaken z) (ready : Ready z s f)
    (points : Parameters.PointsTo z.store f.act name q) (root : q.root = .binding f.act n) :
    ∃ u t rest src y k, u :: t :: rest <:+ z :: prior ∧ stepAt b env t src = some u ∧ src.concerns = s ∧
      Ready t s k ∧ t.strand? s = some y ∧ f.act ∈ y.frames.map Frame.act ∧
      ∃ v, v.places ≠ [] ∧ u.store.root? (.binding f.act name) = some v ∧
        t.store.root? (.binding f.act name) ≠ some v := by
  obtain ⟨v, ts, get, ref, selected⟩ := points
  have mem : q ∈ v.places := by
    rw [Held.places, ref, Option.getD_some]
    exact List.mem_append.mpr (Parameters.points_place selected)
  rcases lastBinding (fun e => by rw [e] at mem; cases mem) ex rows get with initial |
      ⟨u, t, rest, src, sub, step, diff, now, supply⟩
  · obtain ⟨act, _, admits⟩ := StartState.reference initial ref
    obtain ⟨eq, lent⟩ := EntryStart.admits_binding (admits q (Parameters.points_place selected)) root
    have caller : FrameReach.Lends b f.act := ⟨eq, fun empty => by rw [empty] at lent; cases lent⟩
    exact (caller.act_ne act.symm).elim
  have path := JoinStarts.suffix_reaches _ _ _ _ ex sub
  have toEnd := Reaches.step _ _ _ src step path
  have before : t :: rest <:+ prior := by
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · rw [(List.cons.inj eq).2]
      exact List.suffix_refl _
    exact (List.suffix_cons _ _).trans shorter
  have reach := newest_reached (execution_suffix _ _ _ ex (before.trans (List.suffix_cons _ _)))
  have earlier := MemberRestriction.localRows toEnd rows
  have refs := FrameReach.refs_reaches earlier reach
  have old := allocatedTargets (Code.entryStart_formed (P := SourcePt) b) earlier reach
  have named := placeNamed mem
  rw [root] at named
  have bound := old.before refs reach step (supplied rows refs reach step path) now f.act n named
  obtain ⟨live, st, lookup, _, _, _, tail, head⟩ := ready
  have suffix : f.act :: tail.map Frame.act <:+ stackActs st := by
    rw [stackActs, FrameReach.keys, List.map_map]
    change _ <:+ st.frames.map Frame.act
    rw [head, List.map_cons]
    exact List.suffix_refl _
  obtain ⟨y, hy, id, stack⟩ := stackEarlier reach toEnd bound (List.mem_of_find?_eq_some lookup) suffix
  have found := strand?_of_nodup (FrameReach.struct_reaches reach).nd hy
  rw [id, Lineage.foundId lookup] at found
  have keeps : f.act ∈ y.frames.map Frame.act := by
    rw [stackActs, FrameReach.keys, List.map_map] at stack
    exact stack.subset List.mem_cons_self
  have own : src.concerns = s := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨h, hh, act⟩ := List.mem_map.mp keeps
    have running : u.ended = none := by
      cases path with
      | refl => exact live
      | step _ _ _ _ next => exact running_of_stepAt next
    have same := otherBinding reach (MemberRestriction.localRows path rows) step running found ne hh
      (by
        intro i w look member
        obtain ⟨v, atId, free⟩ := allContexts reach earlier (running_of_stepAt step)
          (ordered.before reach toEnd) w (List.mem_of_find?_eq_some look)
        rw [Lineage.foundId look] at atId
        cases look.symm.trans atId
        cases free.symm.trans member) name
    rw [act] at same
    exact diff (same.symm.trans now)
  obtain ⟨x, k, fs, look, clear, frames, _, _, _, _, _, _, _, _, mode, _⟩ := supply
  rw [own, found] at look
  have xy : y = x := Option.some.inj look
  subst x
  have active : y.completed = false := by
    apply Bool.eq_false_iff.mpr
    intro done
    have held := owned_frame (st := y) (f := k) (by rw [frames]; exact List.mem_cons_self)
    rw [(FrameReach.struct_reaches reach).done y hy done] at held
    cases held
  exact ⟨u, t, rest, src, y, k, sub, step, own,
    ⟨running_of_stepAt step, y, found, active, clear, mode, fs, frames⟩, found, keeps,
    v, (fun e => by rw [e] at mem; cases mem), now, diff⟩

/-- The first ready step need not be the frame installation. Resolve
an ordinary entry without equating these steps. A parameter that selects
the frame itself is left to the row that supplied it. -/
theorem ordinaryEntry {prior : ReadOrigins.History} {q : Place} {name : String}
    (ex : Execution b env (z :: prior)) (path : Reaches b env z m)
    (here : Located b.code m) (there : Located b.code z)
    (rows : RowsStayLocalIn b env m) (ordered : NoneTaken m)
    (ready : Ready m s g) (atEntry : Ready z s f)
    (same : f.act = g.readAct) (ordinary : g.point.callAct? = none)
    (plain : f.point.inside = none)
    (selected : PhysicalSelection z f.act name q) (root : q.root = .binding a n)
    (fn : SourceFn) (p : SPos) (pi : PosInfo) :
    InScope m g fn p pi a n ∨
      ∃ r, Parameters.PointsTo z.store f.act name r ∧ r.root = .binding f.act n := by
  have reach := newest_reached ex
  have before := MemberRestriction.localRows path rows
  have order := ordered.before reach path
  have fixed : ∀ key, viewNames z.running (.binding f.act key) = .binding f.act key := by
    intro key
    obtain ⟨_, st, lookup, _, _, _, fs, head⟩ := atEntry
    exact there.fixed (List.mem_of_find?_eq_some lookup) head plain key
  obtain ⟨holder, r, slot, points, rfl⟩ := selected
  have id := (Root.binding.inj (viewNames_injective z.running _ _
    (slot.trans (fixed name).symm))).1
  subst holder
  change viewNames z.running r.root = .binding a n at root
  obtain ⟨d, target⟩ := preimageBinding _ root
  rw [target] at root
  by_cases eq : d = f.act
  · subst d
    exact .inr ⟨r, points, target⟩
  left
  have ne : a ≠ f.act := by
    intro e
    rw [e] at root
    exact eq (Root.binding.inj (viewNames_injective z.running _ _ (root.trans (fixed n).symm))).1
  obtain ⟨v, ts, get, ref, hit⟩ := points
  have mem : r ∈ v.places := by
    rw [Held.places, ref, Option.getD_some]
    exact List.mem_append.mpr (Parameters.points_place hit)
  rcases entryPlace reach before order there atEntry get mem target eq root with gone | caller
  · exact InScope.settled here (reach.trans path) rows (settledLater reach path gone) g fn p pi n
  exact InScope.fromEntry here reach path rows ready atEntry same ordinary caller ne fn p pi n

#print axioms ordinaryEntry
#print axioms selfRow
#print axioms InScope.freshEntry
#print axioms allContexts
#print axioms entryPlace

end Kernel.DescribeProof.MemberStacks
