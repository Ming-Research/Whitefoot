module

public import Whitefoot.CallProof.Climb
public import Whitefoot.CallProof.Launches
public import Whitefoot.CallProof.TouchNames
public import Whitefoot.ConcurrencyProof.Invariants
public import Whitefoot.ConcurrencyProof.StateAccesses

/-!
# Where a frame's names lead, and what they keep [REF-1, WAIT-2, WAIT-3]

The activation that keeps what a frame's function was passed had a frame of its
own that led to this one (`NamesAlong.saved_origin`), and no launch of an
overlap site crosses into a started context (`NameHome.context`). So what a
name stands for, and what a parameter was passed, lie in activations that were
there as the frame runs (`NamesAlong.view_old`). The exchange of names keeps
whether a store's references are well formed (`ranges_renamed`) and which
storages a step kept (`Naming.keeps`).
-/

@[expose] public section


namespace Kernel
attribute [local instance] PointReading.own
set_option allowUnsafeReducibility true
attribute [local reducible] Frame.readAct

namespace CallProof

open Lineage StrandOrder StrandTrace HeldLive

variable {T K C P : Type}

/-! ## A store under other names -/

section
variable {g back : Root → Root} (N : Naming g back)
include N

theorem ranges_renamed (s : Store) : rangesWellFormed (s.renamed g) = rangesWellFormed s := by
  show (s.roots.map fun x => (g x.1, x.2.renamed g)).all rangeHeldOk = s.roots.all rangeHeldOk
  rw [List.all_map]
  congr 1
  funext e
  obtain ⟨r, h⟩ := e
  cases h with
  | range b es ks => exact N.formed (.elems b es)
  | _ => rfl

theorem keys_renamed {s : Store} (nodup : (s.roots.map (·.1)).Nodup) : ((s.renamed g).roots.map (·.1)).Nodup := by
  have same : (s.renamed g).roots.map (·.1) = (s.roots.map (·.1)).map g := by
    show (s.roots.map fun x => (g x.1, x.2.renamed g)).map (·.1) = _
    (rw [List.map_map, List.map_map]) <;> rfl
  rw [same]
  exact List.Pairwise.map g (fun a b ne eq => ne (N.inj a b eq)) nodup

theorem Naming.keeps {tc : TypeCells T} {s t : Store} {w : Place} (h : Store.KeepsStorage tc s t w) :
    Store.KeepsStorage tc (s.renamed g) (t.renamed g) (w.renamed g) := by
  have owned : ∀ {u : Store} {v : Owned}, (u.renamed g).get? (w.renamed g) = some (.owned v) →
      u.get? w = some (.owned v) := by
    intro u v e
    rw [Store.get?_renamed N.inj] at e
    obtain ⟨h, there, eq⟩ := Option.map_eq_some_iff.mp e
    rw [there]
    cases h with
    | owned v' => exact congrArg some eq
    | ref _ _ => simp [Held.renamed] at eq
    | range _ _ _ => simp [Held.renamed] at eq
  have back_ : ∀ {u : Store} {v : Owned}, u.get? w = some (.owned v) →
      (u.renamed g).get? (w.renamed g) = some (.owned v) := by
    intro u v e
    rw [Store.get?_renamed N.inj, e]
    rfl
  obtain ⟨desc, shape, extent, handle⟩ := h
  refine ⟨fun n b c d => ?_, fun k ty ps e => ?_, fun ty i v v' e e' => extent ty i v v' (owned e) (owned e'),
    fun o e => back_ (handle o (owned e))⟩
  · rw [N.desc] at d ⊢
    exact desc n b c d
  · obtain ⟨k', ty', ps', e'⟩ := shape k ty ps (owned e)
    exact ⟨k', ty', ps', back_ e'⟩

end

section
variable [FrameNaming P] (g : Frame P)

/-- A root that holds a reference in neither store is not recalled. -/
theorem _root_.Kernel.Frame.recalls_none {before now : Store} {R : Root} (h : before.holdsReference R = false)
    (k : now.holdsReference R = false) : g.recalls before now R = false := by
  have h' := (g.view_holds before R).trans h
  have k' := (g.view_holds now R).trans k
  show (g.view before).recalls (g.view now) g.act (g.rooted R) = false
  cases e : g.rooted R with
  | binding a x =>
    rw [e] at h' k'
    simp [Store.recalls, h', k']
  | _ => rfl

theorem _root_.Kernel.Frame.inside {u : Sel} {w : Place} (h : Inside (g.seen u) (w.renamed g.rooted)) : Inside u w := by
  have back := g.naming.inside h
  rwa [g.seen_eq, g.naming.sel, g.naming.place] at back

end

/-! ## Contexts -/

section
variable [Code C P] {c : C} {env : Env} {m : Machine P} {ms : Nat → Machine P} {p : Nat}

theorem present_context {x : StrandId} (h : IsContext m x) : Present m x :=
  let ⟨st, look, _⟩ := h
  ⟨st, look⟩

/-- The strand a frame is on owns the origin of its activation. -/
theorem frame_owner (reach : Reaches c env (Machine.start c) m) {s : StrandId} {y : Strand P}
    (look : m.strand? s = some y) {a : ActId} (ha : a ∈ framed y) : Owner m s a.1 := by
  obtain ⟨h, hh, rfl⟩ := mem_framed.mp ha
  have own := StrandOrigins.frameOwner reach look hh
  rwa [← (FrameReach.struct_reaches reach).org y (List.mem_of_find?_eq_some look) h hh] at own

theorem owner_context {s o x : StrandId} (own : Owner m s o) (here : IsContext m x) : x <+: s ↔ x <+: o :=
  ⟨fun h => Lineage.chain h own.under, own.longest x (present_context here)⟩

/-- A context that contains what had a number at an earlier turn was one
then. -/
theorem context_back (run : RunTo c env ms p) {q : Nat} (le : q ≤ p) {x : StrandId} {d : ActId}
    (context : IsContext (ms p) x) (al : FrameStep.Allocated (ms q) d) (pre : x <+: d.1) : IsContext (ms q) x := by
  have path := run.reaches le (Nat.le_refl _)
  have reach := run.started le
  have reserved : Reserved (ms q) d.1 := al.2
  obtain ⟨y, look⟩ := (StrandTrace.growth reach path).old x (reserved.above pre) (present_context context)
  obtain ⟨z, look', same⟩ := HandleOrder.member_kept reach path x y look
  obtain ⟨z', look'', no⟩ := context
  obtain rfl := Option.some.inj (look'.symm.trans look'')
  exact ⟨y, look, same.symm.trans no⟩

end

section
variable [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] {prog : Prog T K} {c : C} {r : Realization T P}
  {env : Env} {ms : Nat → Machine P} {p : Nat}

/-- A context that contains what a launch began contains the frame that
launched it: a member of a taken run is on a strand that is no context, and one
run in order is on its starter's. -/
theorem launched_context (laid : Laid prog c r) (paths : PathsResolveByStep prog r) (run : RunTo c env ms p) {j : Nat}
    {s : StrandId} {st : Strand P} {g : Frame P} {act : ActId} {fn : String} {i : Nat} {f : Fn T K} {b : BodyView T}
    (begins : BeginsAt c env (ms j) s st g (ms (j + 1)) act) (lt : j < p) (at₀ : AtNode prog r g.point fn i f b)
    (none_ : (b.node i).callSite? = none) {z : StrandId} (context : IsContext (ms p) z) (pre : z <+: act.1) :
    z <+: g.act.1 := by
  obtain ⟨reach, live, look, owes, mode, rest, frames⟩ := id begins.running
  have fresh := begins.fresh
  have step : stepBy c env (ms j) s = some (ms (j + 1)) := begins.step
  obtain ⟨y, hy, h, hh, eq⟩ := begins.begun
  have reach' := run.started lt
  have al : FrameStep.Allocated (ms (j + 1)) act := frame_allocated reach' hy (mem_framed.mpr ⟨h, hh, eq⟩)
  have late := context_back run lt context al pre
  have stays : y.id = s → z <+: g.act.1 := by
    intro same
    have here := strand?_of_nodup (FrameReach.struct_reaches reach').nd hy
    have under := (owner_context (frame_owner reach' here (mem_framed.mpr ⟨h, hh, eq⟩)) late).mpr pre
    rw [same] at under
    have early := StateOrder.context_back reach (run.reaches (Nat.le_of_lt lt) (Nat.le_refl _)) look context under
    exact (owner_context (frame_owner reach look (head_framed frames)) early).mp under
  have self := foundId look
  obtain ⟨_, _, raw⟩ := stepBy_next step
  obtain ⟨_, ⟨_, look', active⟩, room⟩ := stepStrand_next_shape raw
  obtain rfl := Option.some.inj (look.symm.trans look')
  obtain ⟨store, evs, ctl, _, windows, row, control⟩ := ReplaySteps.rowRawWith raw look owes mode frames
  have done := ReplaySteps.commitOf step raw
  have ends : Ends c g ctl := ⟨_, _, _, _, row⟩
  have hy' := hy
  rw [done] at hy'
  rcases control_ran (c := c) (new := fun _ => True) (st := { st with steps := st.steps + 1, windows }) frames mode ends
      (fun _ _ => trivial) control y hy' with old | ⟨_, _, same⟩ | ⟨_, ⟨took, xs, cells, next, rfl⟩ | ⟨_, _, _, _, _, rfl, _⟩⟩
  · rw [ReplaySteps.stamped_strands] at old
    exact absurd eq (fresh y old h hh)
  · exact stays (same.trans self)
  · rw [ReplaySteps.stamped_counts] at took
    have ready : Launch.Running c env (ms j) st g rest store evs (.overlap xs cells next) :=
      ⟨live, by rw [self]; exact look, active, room, owes, mode, frames, row⟩
    have left := Launch.takenExact ready took (by rw [self]; exact step)
    have mem := hy
    rw [left.strands] at mem
    obtain ⟨x, hx, eqx⟩ := List.mem_map.mp mem
    split at eqx
    · exact stays ((congrArg Strand.id eqx).symm.trans self)
    subst eqx
    rcases List.mem_append.mp hx with old | born
    · exact absurd eq (fresh x old h hh)
    obtain ⟨d, e, _, made⟩ := Launch.columnMem born
    subst made
    obtain rfl := List.mem_singleton.mp hh
    subst act
    have pre : z <+: g.origin ++ [((ms j).counts g.origin).started + d] := pre
    rcases lastChild pre with earlier | whole
    · have org := (FrameReach.struct_reaches reach).org st (List.mem_of_find?_eq_some look) g
        (by rw [frames]; exact List.mem_cons_self)
      rw [org]
      exact earlier
    · have here := strand?_of_nodup (FrameReach.struct_reaches reach').nd hy
      obtain ⟨w, found, no⟩ := late
      rw [whole] at found
      cases Option.some.inj (here.symm.trans found)
      exact Bool.noConfusion (show true = false from no)
  · obtain ⟨_, there, _⟩ := (laid.frames_known paths.selfTail run j (Nat.le_of_lt lt) st
      (List.mem_of_find?_eq_some look)).1 g (by rw [frames]; exact List.mem_cons_self)
    obtain ⟨_, _, _, _, at', _, call, _⟩ := laid.calls there ends rfl
    obtain ⟨_, rfl, _, rfl⟩ := at₀.same at'
    rw [none_] at call
    cases call

variable [FrameNaming P] {x : String} {owner : ActId} {h : Frame P}

/-- The owner of a name and the frame that uses it are in the same contexts. -/
theorem NameHome.context (path : NameHome prog r c env ms p x owner h) (laid : Laid prog c r)
    (paths : PathsResolveByStep prog r) (run : RunTo c env ms p) {z : StrandId} (context : IsContext (ms p) z) :
    z <+: h.act.1 ↔ z <+: owner.1 := by
  refine ⟨?_, fun pre => pre.trans (begun_prefix path.descends)⟩
  induction path with
  | localAt eq _ =>
    intro pre
    rw [eq]
    exact pre
  | member _ start lt node none_ _ ih => exact fun pre => ih (launched_context laid paths run start lt node none_ context pre)

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
/-- The owner of a name had a frame, which used the name for its own binding. -/
theorem NameHome.origin (path : NameHome prog r c env ms p x owner h) : ∀ {t : Nat}, t ≤ p → ∀ {y : Strand P},
    y ∈ (ms t).strands → h ∈ y.frames →
    ∃ t', t' ≤ p ∧ ∃ y' ∈ (ms t').strands, ∃ o ∈ y'.frames, o.act = owner ∧ o.home x = owner := by
  induction path with
  | localAt eq home => exact fun le y hy hh => ⟨_, le, y, hy, _, hh, eq.symm, home⟩
  | member _ start lt _ _ _ ih => exact fun _ _ _ _ => ih (Nat.le_of_lt lt) (running_mem start.running).1 (running_mem start.running).2

end

section
variable [FrameNaming P] [Code C P] {prog : Prog T K} {c : C} {r : Realization T P}
  {env : Env} {ms : Nat → Machine P} {p : Nat} (N : NamesAlong prog r c env ms p) (run : RunTo c env ms p)

include N in
/-- The activation that keeps what a frame's function was passed had a frame. -/
theorem NamesAlong.saved_origin {t : Nat} (le : t ≤ p) {y : Strand P} (hy : y ∈ (ms t).strands) {h : Frame P}
    (hh : h ∈ y.frames) : ∃ t', t' ≤ t ∧ ∃ y' ∈ (ms t').strands, h.savedAct ∈ framed y' ∧ (ms t').hasSaved h.savedAct := by
  obtain ⟨t', le', y', hy', o, ho, act, home⟩ := (N.homes t le y hy h hh (entryName "")).origin (Nat.le_refl t) hy hh
  exact ⟨t', le', y', hy', mem_framed.mpr ⟨o, ho, act.trans (h.home_saved "")⟩, y', hy', o, ho,
    (o.home_saved "").symm.trans (home.trans (h.home_saved ""))⟩

include N run in
/-- The entry keeps what it was passed itself. -/
theorem NamesAlong.start_saved : (ms 0).hasSaved (startFrame (P := P) c).act := by
  have there : (ms 0).hasFrame (startFrame (P := P) c).act := by
    rw [run.1]
    exact ⟨{ id := [], frames := [{ point := Code.entry c, act := (Code.entryStart (P := P) c).act, origin := [] }] },
      List.mem_singleton.mpr rfl, _, List.mem_singleton.mpr rfl, rfl⟩
  obtain ⟨y, hy, h, hh, first⟩ := there
  exact ⟨y, hy, h, hh, (Frame.saved_plain fun x =>
    (N.homes 0 (Nat.zero_le _) y hy h hh x).first (run.before (Nat.zero_le _)) first).trans first⟩

include N in
/-- What a parameter of a frame was passed is what the owner of its entry name
held when that activation had a frame. -/
theorem NamesAlong.saved_before (refs : ReferencesKept c env prog r ms p) {t : Nat} (le : t ≤ p) {y : Strand P}
    (hy : y ∈ (ms t).strands) {h : Frame P} (hh : h ∈ y.frames) {x : String} {u : Sel}
    (hu : rootSel (ms t).store h.savedAct (.refParam x) = some u) :
    ∃ t', t' ≤ t ∧ ∃ y' ∈ (ms t').strands, h.savedAct ∈ framed y' ∧
      rootSel (ms t').store h.savedAct (.refParam x) = some u := by
  obtain ⟨t', le', y', hy', ha, saved⟩ := N.saved_origin le hy hh
  exact ⟨t', le', y', hy', ha,
    (referent_congr (refs.entries t' t _ x le' le saved ⟨y, hy, h, hh, rfl⟩)).symm.trans hu⟩

include N run in
/-- What a path of a frame starts at is, by its machine name, of activations
with a number. -/
theorem NamesAlong.view_old (refs : ReferencesKept c env prog r ms p) (rows : RowsStayLocalIn c env (ms p)) {j : Nat}
    (le : j ≤ p) {s : StrandId} {st : Strand P} {g : Frame P} (running : RunningFrame c env (ms j) s st g) {R : SRoot}
    {v : Sel} (hv : rootSel (g.view (ms j).store) g.act R = some v) :
    v.RootsIn fun R' => ∀ d i, g.rooted R' = .binding d i → FrameStep.Allocated (ms j) d := by
  cases R with
  | binding x =>
    obtain rfl : Sel.one (Place.binding g.act x) = v := Option.some.inj hv
    refine ⟨fun q hq d i eq => ?_, fun b hb => by cases hb⟩
    obtain rfl := List.mem_singleton.mp hq
    obtain ⟨rfl, _⟩ := Root.binding.inj ((g.rooted_act x).symm.trans eq)
    exact N.home_allocated run le running x
  | refParam x =>
    rw [g.view_param] at hv
    obtain ⟨v₀, was, rfl⟩ := Option.map_eq_some_iff.mp hv
    obtain ⟨t', le', y', hy', ha, was'⟩ := N.saved_before refs le (running_mem running).1 (running_mem running).2 was
    have early := Nat.le_trans le' le
    rw [g.seen_eq]
    refine roots_renamed (start_old (run.started early)
      (MemberRestriction.localRows (run.reaches early (Nat.le_refl _)) rows) hy' ha was') fun R' old d i eq => ?_
    rw [g.naming.left] at eq
    exact allocated_along (run.started early) (run.reaches le' le) (old d i eq)
  | constant k =>
    obtain rfl : Sel.one ⟨.constant k, []⟩ = v := Option.some.inj hv
    refine ⟨fun q hq d i eq => ?_, fun b hb => by cases hb⟩
    obtain rfl := List.mem_singleton.mp hq
    exact absurd ((g.rooted_constant k).symm.trans eq) fun h => by cases h
  | state x =>
    simp only [rootSel] at hv
    split at hv
    · rename_i o _ _
      obtain rfl := Option.some.inj hv
      refine ⟨fun q hq d i eq => ?_, fun b hb => by cases hb⟩
      obtain rfl := List.mem_singleton.mp hq
      exact absurd ((g.rooted_state o).symm.trans eq) fun h => by cases h
    · cases hv

#print axioms NameHome.context
#print axioms NamesAlong.view_old

end

end CallProof
end Kernel
