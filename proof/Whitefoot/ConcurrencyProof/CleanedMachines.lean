module

public import Whitefoot.ConcurrencyProof.StepQueue
public import Whitefoot.ConcurrencyProof.CleanupBeside
public import Whitefoot.ConcurrencyProof.OwedEnds
public import Whitefoot.ConcurrencyProof.CleanupOrder

/-!
# What a machine keeps through cleanups and further steps

A machine an execution reaches keeps what `Sound` says. So does the machine
after one cleanup step of it, wherever that step stands in its queue
(`Sound.clean`), and the machine after any step of that one (`Sound.step`).
A machine some of whose cleanups are done need not be reached; what the
comparison with the machine it was cleaned from asks of it follows from
`Sound`.
-/

@[expose] public section


namespace Kernel
namespace CleanedMachines

open CleanupOrder CleanupReached

variable {C P : Type} {a m n q r M : Machine P} {s : StrandId} {o : ObjId} {st : Strand P}
  {before after pend : List Pending} {x : Pending}

/-! ## One step of a cleanup -/

/-- The step `x` of the cleanup of `o`, owed by `st` between `before` and
`after`, takes `q` to `r`: it makes `M` and brings `pend`. -/
structure Cut (q : Machine P) (o : ObjId) (st : Strand P) (before : List Pending) (x : Pending)
    (after pend : List Pending) (M r : Machine P) : Prop where
  first : First q st before x after
  good : r.Cleanable
  same : q.SameBesideCleanup r
  view : (view q).step o = some (view r)
  strands : M.strands = q.strands
  core : MoreHandles.core M = MoreHandles.core q
  eq : r = M.setStrand { st with pending := before ++ (pend ++ after) }
  trace : ∃ ks : List EvKind, M.trace.toList = q.trace.toList ++ ks.map (event st.id (q.originOf st.id))
  entry : ∀ p ∈ owedAll q, r.cleanupEntry p = q.cleanupEntry p
  entries : ∀ p ∈ pend, r.cleanupEntry p = true
  act :
    (∃ ob walk, (CleanupOrder.view q).EndOwed o ob walk ∧ x = .endOfLife o none ∧
      CleanupOrder.view r = (CleanupOrder.view q).afterEnd o ob walk ∧ M.store = q.store ∧
      endOfLife q st.id o none = .ok (M, pend)) ∨
    ∃ ob walk h, (CleanupOrder.view q).ReleaseOwed o ob walk h ∧ x = .release ⟨ob.kind.root o, []⟩ walk ∧
      CleanupOrder.view r = (CleanupOrder.view q).afterRelease o ⟨ob.kind.root o, []⟩ walk h ∧
      M.store = q.store.setRoot (ob.kind.root o) none ∧
      release walk q st.id ⟨ob.kind.root o, []⟩ = .ok (M, pend)

/-- Every step of a cleanup is one. -/
theorem cut (g : q.Cleanable) (h : q.cleanAt s = some r) :
    ∃ st before x after pend o M, q.strand? s = some st ∧ st.id = s ∧ Cut q o st before x after pend M r := by
  obtain ⟨st, before, x, after, look, id, f, clean⟩ := first_at h
  have look' : q.strand? st.id = some st := by rw [id]; exact look
  obtain ⟨o, un, cl⟩ := entry_cleans f.entry
  have owes := owed_first g f.owed un cl
  rcases (goodView g).owed o x owes with ⟨ob, walk, at'⟩ | ⟨ob, walk, h, at'⟩
  · obtain rfl := Option.some.inj (owes.symm.trans at'.owed)
    obtain ⟨n₀, moved⟩ := moved_end (st := st) g f.owed at'
    obtain ⟨n₁, done⟩ := moved.cleaned g f
    obtain rfl := Option.some.inj (clean.symm.trans done.first)
    have made := lifeMakes g.recorded st.id at'.obj at'.live at'.walks
    obtain ⟨M, hM⟩ : ∃ M : Machine P, M = { q with
        objects := (q.setObj o { ob with live := false }).objects
        trace := q.trace ++ ([EvKind.endOfLife o false].map (event st.id (q.originOf st.id))).toArray } := ⟨_, rfl⟩
    rw [← hM] at made
    have strands : M.strands = q.strands := by rw [hM]
    have ran := cleanFirst_runs (n₀ := M) (pend := [.release ⟨ob.kind.root o, []⟩ walk]) (e := []) f
      (by unfold Machine.strand?; rw [strands]; exact look')
      (by simp only [pendingStep, made])
    refine ⟨st, before, _, after, _, o, M, look, id, {
      first := f
      good := done.good
      same := done.same
      view := done.view
      strands := strands
      core := by rw [hM]; rfl
      eq := Option.some.inj (clean.symm.trans ran)
      trace := ⟨[.endOfLife o false], by rw [hM]; exact FrameStep.trace_toList_append _ _⟩
      entry := done.entry
      entries := done.entries
      act := .inl ⟨ob, walk, at', rfl, ?_, by rw [hM], made⟩ }⟩
    exact Option.some.inj (done.view.symm.trans (View.step_end at'))
  · obtain rfl := Option.some.inj (owes.symm.trans at'.owed)
    have root : (⟨ob.kind.root o, []⟩ : Place).root = .frozen o ∨ (⟨ob.kind.root o, []⟩ : Place).root = .word o :=
      unshared_root (ReplayCleanup.cleanup_clean (m := q) at'.obj at'.dead at'.zero) at'.obj at'.kind
    have last := (g.follows st f.mem before after _ walk o f.queue root).2.2
    obtain ⟨pend', n₀, moved⟩ := moved_release (st := st) g f.owed last at'
    obtain ⟨n₁, done⟩ := moved.cleaned g f
    obtain rfl := Option.some.inj (clean.symm.trans done.first)
    obtain ⟨t₀, objs, tr, pend, made, started, ends⟩ := releaseMakes g.recorded st.id at'.root fun y => by
      by_cases hy : y ∈ ReplayOwed.walked walk h
      · obtain ⟨ob', found, _, _, most⟩ := at'.handle (goodView g) hy
        have found' : q.obj? y = some ob' := found
        simpa [Machine.outstanding, found'] using most
      · rw [List.count_eq_zero.mpr hy]
        exact Nat.zero_le _
    obtain ⟨M, hM⟩ : ∃ M : Machine P, M = { q with
        store := q.store.setRoot (ob.kind.root o) none, objects := objs, trace := tr } := ⟨_, rfl⟩
    rw [← hM] at made
    have strands : M.strands = q.strands := by rw [hM]
    obtain ⟨e, run⟩ : ∃ e, pendingStep q { st with pending := after } (.release ⟨ob.kind.root o, []⟩ walk) =
        .next (M.setStrand { st with pending := pend ++ after }) e := by
      simp only [pendingStep, made]
      exact ⟨_, rfl⟩
    have ran := cleanFirst_runs (n₀ := M) f (by unfold Machine.strand?; rw [strands]; exact look') run
    have viewed := Option.some.inj (done.view.symm.trans (View.step_release at'))
    refine ⟨st, before, _, after, pend, o, M, look, id, {
      first := f
      good := done.good
      same := done.same
      view := done.view
      strands := strands
      core := by rw [hM]; rfl
      eq := Option.some.inj (clean.symm.trans ran)
      trace := ⟨(.access { kind := .consume, place := ⟨ob.kind.root o, []⟩ } :: freed h) ++
        (ReplayOwed.walked walk h).map EvKind.handleEnd, by
          rw [hM]
          refine ends.trace.trans ?_
          show t₀.toList ++ ((ReplayOwed.walked walk h).map EvKind.handleEnd).map
            (event st.id (q.originOf st.id)) = _
          rw [started, List.append_assoc, ← List.map_append]⟩
      entry := done.entry
      entries := fun p hp => ?_
      act := .inr ⟨ob, walk, h, at', rfl, viewed, by rw [hM], made⟩ }⟩
    obtain ⟨held, _, _, get, _, _, _, _, _, _, E, _⟩ := ReplayOwed.released made
    obtain rfl : held = h := by
      rw [Store.get?_root] at get
      exact Option.some.inj (get.symm.trans at'.root)
    obtain ⟨y, hy, rfl⟩ := E.queued p hp
    obtain ⟨ob', found, _, k, _⟩ := at'.handle (goodView g) hy
    have after' : r.obj? y = some (less ob' ((ReplayOwed.walked walk held).count y)) := by
      have e := congrFun (congrArg View.obj viewed) y
      rw [View.afterRelease_obj, found] at e
      exact e
    exact unshared_iff.mpr ⟨_, after', k⟩

namespace Cut

variable (k : Cut q o st before x after pend M r)
include k

theorem mem_new {t : Strand P} (h : t ∈ r.strands) :
    t = { st with pending := before ++ (pend ++ after) } ∨ (t ∈ q.strands ∧ t.id ≠ st.id) := by
  rw [k.eq] at h
  rcases mem_set h with e | ⟨h, ne⟩
  · exact .inl e
  · exact .inr ⟨by rw [← k.strands]; exact h, ne⟩

theorem here : { st with pending := before ++ (pend ++ after) } ∈ r.strands := by
  rw [k.eq]
  exact OwedEnds.self_setStrand (x := st) (by rw [k.strands]; exact k.first.mem) rfl

theorem there {t : Strand P} (h : t ∈ q.strands) (ne : t.id ≠ st.id) : t ∈ r.strands := by
  rw [k.eq]
  exact OwedEnds.mem_setStrand (by rw [k.strands]; exact h) ne

/-- An owed step is one that was owed, or one the cleanup step brings. -/
theorem owed_new {p : Pending} (h : p ∈ owedAll r) : p ∈ owedAll q ∨ p ∈ pend := by
  obtain ⟨t, ht, hp⟩ := mem_owedAll.mp h
  rcases k.mem_new ht with rfl | ⟨old, _⟩
  · rcases List.mem_append.mp hp with hp | hp
    · exact .inl (mem_owedAll.mpr ⟨st, k.first.mem, by rw [k.first.queue]; exact List.mem_append_left _ hp⟩)
    · rcases List.mem_append.mp hp with hp | hp
      · exact .inr hp
      · exact .inl (mem_owedAll.mpr ⟨st, k.first.mem, by
          rw [k.first.queue]
          exact List.mem_append_right _ (List.mem_cons_of_mem _ hp)⟩)
  · exact .inl (mem_owedAll.mpr ⟨t, old, hp⟩)

theorem brought {p : Pending} (h : p ∈ pend) : p ∈ owedAll r :=
  mem_owedAll.mpr ⟨_, k.here, List.mem_append_right _ (List.mem_append_left _ h)⟩

theorem counts (y : StrandId) : r.counts y = q.counts y := by
  have e := congrArg (fun u : Machine P => u.counts y) k.core
  rw [k.eq]
  exact e

theorem walks (y : ObjId) : r.walk? y = q.walk? y := by
  have e := congrArg (fun u : Machine P => u.walk? y) k.core
  rw [k.eq]
  exact e

theorem root {ρ : Root} {v : Held} (h : r.store.root? ρ = some v) : q.store.root? ρ = some v := by
  have h : (CleanupOrder.view r).root ρ = some v := h
  rcases k.act with ⟨_, _, _, _, e, _⟩ | ⟨_, _, _, _, _, e, _⟩
  · rw [e] at h
    exact h
  · rw [e, View.afterRelease_root] at h
    split at h
    · cases h
    · exact h

theorem life : OtherStep.Life q r := by
  intro y
  show OtherStep.Progress ((CleanupOrder.view q).obj y) ((CleanupOrder.view r).obj y)
  rcases k.act with ⟨ob, _, at', _, e, _⟩ | ⟨_, _, _, _, _, e, _⟩
  · rw [e, View.afterEnd_obj]
    split
    · rename_i eq
      rw [eq, at'.obj]
      exact ⟨rfl, id, fun _ => rfl, fun _ => .inr at'.zero⟩
    · exact .refl _
  · rw [e, View.afterRelease_obj]
    cases (CleanupOrder.view q).obj y with
    | none => trivial
    | some b => exact ⟨rfl, fun z => by simp [less, z], id, .inl⟩

theorem unshared (y : ObjId) : r.unshared y = q.unshared y := by
  have l := k.life y
  unfold Machine.unshared
  cases hq : q.obj? y with
  | none =>
    cases hr : r.obj? y with
    | none => rfl
    | some b =>
      exfalso
      have hr : (CleanupOrder.view r).obj y = some b := hr
      have hq : (CleanupOrder.view q).obj y = none := hq
      rcases k.act with ⟨ob, _, at', _, e, _⟩ | ⟨_, _, _, _, _, e, _⟩
      · rw [e, View.afterEnd_obj] at hr
        split at hr
        · rename_i eq
          rw [eq, at'.obj] at hq
          cases hq
        · rw [hq] at hr
          cases hr
      · rw [e, View.afterRelease_obj, hq] at hr
        cases hr
  | some b =>
    rw [hq] at l
    cases hr : r.obj? y with
    | none =>
      rw [hr] at l
      exact l.elim
    | some b' =>
      rw [hr] at l
      have kind : b'.kind = b.kind := l.1
      simp [kind]

/-- The step makes no object. -/
theorem known {y : ObjId} {b : Obj} (h : r.obj? y = some b) : ∃ a, q.obj? y = some a := by
  have h : (CleanupOrder.view r).obj y = some b := h
  rcases k.act with ⟨ob, _, at', _, e, _⟩ | ⟨_, _, _, _, _, e, _⟩
  · rw [e, View.afterEnd_obj] at h
    split at h
    · rename_i eq
      exact ⟨ob, by rw [eq]; exact at'.obj⟩
    · exact ⟨b, h⟩
  · rw [e, View.afterRelease_obj] at h
    obtain ⟨a, ha, _⟩ := Option.map_eq_some_iff.mp h
    exact ⟨a, ha⟩

/-- An object with no handle has none after the step. -/
theorem handles_zero {y : ObjId} (zero : q.outstanding y = 0) : r.outstanding y = 0 := by
  cases hr : r.obj? y with
  | none => simp [Machine.outstanding, hr]
  | some b =>
    obtain ⟨a, ha⟩ := k.known hr
    have l := k.life y
    rw [ha, hr] at l
    rw [outstanding_some ha] at zero
    rw [outstanding_some hr]
    exact l.2.1 zero

/-- The step's events are of the strand that owes the cleanup. -/
theorem events_other {y : StrandId} (ne : y ≠ st.id) : strandEvents r.trace y = strandEvents q.trace y := by
  obtain ⟨ks, e⟩ := k.trace
  have same : r.trace = M.trace := by
    rw [k.eq]
    rfl
  rw [same, events_new e y, ite_eq_right ne, List.append_nil]

/-- What was due of each strand's ends of life, and what the step takes and
brings. -/
theorem total (nd : (q.strands.map (·.id)).Nodup) (i : ObjId) :
    Reachability.total r.strands i + Reachability.due [x] i =
      Reachability.total q.strands i + Reachability.due pend i := by
  have look : q.strands.find? (·.id == ({ st with pending := before ++ (pend ++ after) } : Strand P).id) = some st :=
    strand?_of_nodup nd k.first.mem
  have both := Reachability.replace_total nd look i
  have eq : r.strands = q.strands.map fun z =>
      if z.id == ({ st with pending := before ++ (pend ++ after) } : Strand P).id then
        { st with pending := before ++ (pend ++ after) } else z := by
    rw [k.eq, ← k.strands]
    rfl
  rw [← eq, k.first.queue] at both
  rw [show before ++ x :: after = before ++ ([x] ++ after) from rfl] at both
  simp only [Reachability.due_append] at both
  omega

end Cut

/-! ## What every machine keeps -/

/-- An end of life owed of a frozen or one-word object gives its value to no
place. -/
def Sole (m : Machine P) : Prop :=
  ∀ (o : ObjId) (d : Option Place), Pending.endOfLife o d ∈ owedAll m → m.unshared o = true → d = none

/-- What a machine an execution reaches keeps through the cleanups it owes
and through further steps. -/
structure Sound (m : Machine P) : Prop where
  frame : FrameStep.Inv m
  safe : Reachability.Safe m
  other : OtherStep.Inv m
  owed : OwedEnds.Owed m
  sole : Sole m

theorem Sound.reached [Code C P] {c : C} {env : Env} (premises : CleanupPremises c env)
    (reached : Reaches c env.unordered (Machine.start c) m) : Sound m where
  frame := FrameStep.inv_reaches reached (FrameStep.inv_start c)
  safe := Reachability.reached reached
  other := OtherStep.Inv.path reached (OtherStep.Inv.start c)
  owed := OwedEnds.owed_reaches reached
  sole := by
    intro o d mem un
    obtain ⟨st, hst, hd⟩ := mem_owedAll.mp mem
    exact ((premises.owned m reached).queued st hst _ hd un).2.1

/-- An object whose end of life is owed lives and has no handle. -/
theorem Sound.due (h : Sound m) {d : Option Place} (mem : Pending.endOfLife o d ∈ owedAll m) :
    ∃ ob, m.obj? o = some ob ∧ ob.handles = 0 ∧ ob.live = true := by
  obtain ⟨t, ht, hd⟩ := mem_owedAll.mp mem
  refine Reachability.Facts.owed h.safe (Nat.lt_of_lt_of_le ?_ (Reachability.due_le ht o))
  unfold Reachability.due
  exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hd, by simp⟩)

/-- A cleanup a strand of a machine owes is what `OtherStep.Owed` says. -/
theorem entry_owed (g : r.Cleanable) (t : Strand P) {p : Pending} (mem : p ∈ owedAll r)
    (entry : r.cleanupEntry p = true) : OtherStep.Owed r t p := by
  obtain ⟨u, hu, hp⟩ := mem_owedAll.mp mem
  have res := (g.owned.queued u hu p hp entry).2
  cases p with
  | drop => trivial
  | endOfLife i d =>
    obtain ⟨_, ob, _, found, _, zero, _⟩ := res
    exact ⟨ob, found, zero⟩
  | release p w =>
    refine .inl ?_
    simp only [Machine.cleanupEntry] at entry
    cases e : r.cleanupObject? p with
    | none => simp [e] at entry
    | some i =>
      obtain ⟨ob, found, dead, zero, place⟩ := ReplayCleanup.cleanup_some e
      exact ⟨i, ob, found, dead, zero, place⟩

/-- One step of a cleanup keeps it. -/
theorem Sound.clean (h : Sound q) (k : Cut q o st before x after pend M r) : Sound r where
  frame := by
    have same : ∀ z, Lineage.Reserved q z → Lineage.Reserved r z := fun z old =>
      FrameStep.reservedGrow old fun y => by rw [k.counts y]; exact Nat.le_refl _
    have from_ : ∀ y ∈ r.strands, ∃ t ∈ q.strands, y.id = t.id ∧ y.frames = t.frames := by
      intro y hy
      rcases k.mem_new hy with rfl | ⟨old, _⟩
      · exact ⟨st, k.first.mem, rfl, rfl⟩
      · exact ⟨y, old, rfl, rfl⟩
    refine ⟨k.good.recorded, fun act name held => ?_, fun act mem => ?_, fun y hy => ?_, fun y hy f hf => ?_,
      fun y => ?_⟩
    · obtain ⟨v, found⟩ := Option.isSome_iff_exists.mp held
      exact (k.same.acts act).mp (h.frame.bound act name (by rw [k.root found]; rfl))
    · obtain ⟨lt, old⟩ := h.frame.acts act ((k.same.acts act).mpr mem)
      exact ⟨by rw [k.counts]; exact lt, same _ old⟩
    · obtain ⟨t, ht, e, _⟩ := from_ y hy
      rw [e]
      exact same _ (h.frame.ids t ht)
    · obtain ⟨t, ht, _, e⟩ := from_ y hy
      rw [e] at hf
      exact same _ (h.frame.frames t ht f hf)
    · rw [k.counts]
      exact h.frame.first y
  safe := by
    have nd : (q.strands.map (·.id)).Nodup := h.safe.ids
    have all := k.total nd
    rw [k.eq] at all ⊢
    rcases k.act with ⟨ob, walk, at', rfl, _, _, made⟩ | ⟨ob, walk, v, at', rfl, _, _, made⟩
    · have pos : 0 < Reachability.total q.strands o := by
        have mem : Pending.endOfLife o none ∈ st.pending := by
          rw [k.first.queue]
          exact List.mem_append_right _ List.mem_cons_self
        refine Nat.lt_of_lt_of_le ?_ (Reachability.due_le k.first.mem o)
        unfold Reachability.due
        exact List.length_pos_of_mem (List.mem_filter.mpr ⟨mem, by simp⟩)
      obtain ⟨facts, quiet⟩ := Reachability.Facts.life h.safe pos made
      refine facts.install _ fun i => ?_
      have one := all i
      rw [Reachability.due_zero quiet i] at one
      unfold Reachability.remove
      by_cases e : i = o
      · subst e
        have here : Reachability.due [Pending.endOfLife i none] i = 1 := by simp [Reachability.due]
        rw [here] at one
        rw [ite_eq_left rfl]
        omega
      · rw [ite_eq_right e]
        omega
    · have facts := Reachability.Facts.release h.safe made
      refine facts.install _ fun i => ?_
      have one := all i
      unfold Reachability.add
      omega
  other := by
    refine ⟨fun y b hb dead => (k.life.dead h.other.dead hb dead).1, fun t ht p hp => ?_⟩
    rcases k.mem_new ht with rfl | ⟨old, _⟩
    · have was : ∀ p ∈ st.pending, OtherStep.Owed r { st with pending := before ++ (pend ++ after) } p := by
        intro p hp
        have o := (h.other.owes st k.first.mem p hp).life k.life
        cases p <;> exact o
      rcases List.mem_append.mp hp with hp | hp
      · exact was p (by rw [k.first.queue]; exact List.mem_append_left _ hp)
      · rcases List.mem_append.mp hp with hp | hp
        · exact entry_owed k.good _ (k.brought hp) (k.entries p hp)
        · exact was p (by rw [k.first.queue]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hp))
    · exact (h.other.owes t old p hp).life k.life
  owed := by
    have ends : ∀ i, OwedEnds.Due r i → (OwedEnds.Due q i ∧ ∀ d, x ≠ .endOfLife i d) ∨
        ∃ d, Pending.endOfLife i d ∈ pend := by
      intro i d
      have d : OwedEnds.Due M i := by
        rw [k.eq] at d
        exact d
      rcases k.act with ⟨ob, walk, at', rfl, _, _, made⟩ | ⟨ob, walk, v, at', rfl, _, _, made⟩
      · obtain ⟨old, ne⟩ := OwedEnds.ends_life made i d
        exact .inl ⟨old, fun _ e => by cases e; exact ne rfl⟩
      · exact (OwedEnds.ends_release made i d).imp_left fun old => ⟨old, fun _ e => by cases e⟩
    intro i d
    rcases ends i d with ⟨old, ne⟩ | ⟨d', mem⟩
    · obtain ⟨t, ht, d', mem⟩ := h.owed i old
      by_cases e : t.id = st.id
      · have same : t = st := Option.some.inj ((strand?_of_nodup h.safe.ids ht).symm.trans
          (by rw [e]; exact strand?_of_nodup h.safe.ids k.first.mem))
        rw [same, k.first.queue] at mem
        refine ⟨_, k.here, d', ?_⟩
        rcases List.mem_append.mp mem with mem | mem
        · exact List.mem_append_left _ mem
        · rcases List.mem_cons.mp mem with eq | mem
          · exact absurd eq.symm (ne d')
          · exact List.mem_append_right _ (List.mem_append_right _ mem)
      · exact ⟨t, k.there ht e, d', mem⟩
    · exact ⟨_, k.here, d', List.mem_append_right _ (List.mem_append_left _ mem)⟩
  sole := by
    intro i d mem un
    rcases k.owed_new mem with old | new
    · exact h.sole i d old (by rw [← k.unshared]; exact un)
    · obtain ⟨u, hu, hp⟩ := mem_owedAll.mp mem
      exact (k.good.owned.queued u hu _ hp (k.entries _ new)).2.1

/-! ## A step of a source -/

/-- What a step has done to `a` before it sets its strand's record: it queues
no end of life. -/
def Old (a m : Machine P) : Prop :=
  ∀ t ∈ m.strands, ∀ o d, Pending.endOfLife o d ∈ t.pending → Pending.endOfLife o d ∈ owedAll a

/-- An end of life owed after a step was owed before it, gives its value to
no place, or is of a shared object. -/
def Fresh (a m : Machine P) : Prop :=
  ∀ t ∈ m.strands, ∀ o d, Pending.endOfLife o d ∈ t.pending →
    Pending.endOfLife o d ∈ owedAll a ∨ d = none ∨ m.unshared o = false

theorem Old.same (h : Old a m) (e : n.strands = m.strands) : Old a n := by
  intro t ht
  rw [e] at ht
  exact h t ht

theorem Old.more (h : Old a m) {B : List (Strand P)} (e : n.strands = m.strands ++ B)
    (none : ∀ t ∈ B, t.pending = []) : Old a n := by
  intro t ht o d mem
  rw [e] at ht
  rcases List.mem_append.mp ht with ht | ht
  · exact h t ht o d mem
  · rw [none t ht] at mem
    cases mem

theorem Old.set (h : Old a m) (e : n.strands = m.strands) {X : Strand P}
    (new : ∀ o d, Pending.endOfLife o d ∈ X.pending →
      Pending.endOfLife o d ∈ owedAll a ∨ d = none ∨ n.unshared o = false) : Fresh a (n.setStrand X) := by
  intro t ht o d mem
  rcases mem_set ht with rfl | ⟨ht, _⟩
  · exact new o d mem
  · rw [e] at ht
    exact .inl (h t ht o d mem)

/-- Only the end of a shared object's last handle queues an end of life that
gives the object's value to a place. -/
theorem endHandle_sole {y : StrandId} {i : ObjId} {to : Option Place} {ps : List Pending}
    (ok : endHandle m y i to = .ok (n, ps)) {o : ObjId} {d : Option Place} (mem : Pending.endOfLife o d ∈ ps) :
    d = none ∨ n.unshared o = false := by
  unfold endHandle at ok
  split at ok
  · cases ok
  · rename_i ob look
    split at ok
    · cases ok
    · dsimp only at ok
      split at ok
      · cases ok
        injection List.mem_singleton.mp mem with e₁ e₂
        rw [e₁, e₂]
        by_cases kind : ob.kind = .shared
        · refine .inr ?_
          unfold Machine.unshared
          rw [ReplayOwed.emit_obj, ReplayOwed.obj_set, look]
          simp [kind]
        · exact .inl (by simp [kind])
      · cases ok
        cases mem

theorem complete_sole {y : StrandId} : ∀ {os : List ObjId} {m n : Machine P} {ps : List Pending},
    completeStatement m y os = .ok (n, ps) → ∀ o d, Pending.endOfLife o d ∈ ps → d = none
  | [], m, n, ps, ok => by
    simp only [completeStatement, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨_, rfl⟩ := ok
    intro o d mem
    cases mem
  | i :: os, m, n, ps, ok => by
    rw [completeStatement] at ok
    split at ok
    · cases ok
    · rename_i first
      split at ok
      · cases ok
      · rename_i rest
        cases ok
        intro o d mem
        rcases List.mem_append.mp mem with mem | mem
        · unfold endHandle at first
          split at first
          · cases first
          · split at first
            · cases first
            · dsimp only at first
              split at first
              · cases first
                injection List.mem_singleton.mp mem with _ e
                rw [e]
                split <;> rfl
              · cases first
                cases mem
        · exact complete_sole rest o d mem

theorem close_sole {y : StrandId} {hs : List ObjId} {p to : Place} {ps : List Pending}
    (ok : Kernel.close m y hs p to = .ok (n, ps)) {o : ObjId} {d : Option Place}
    (mem : Pending.endOfLife o d ∈ ps) : d = none ∨ n.unshared o = false := by
  simp only [Kernel.close] at ok
  split at ok
  · exact endHandle_sole ok mem
  all_goals cases ok

theorem life_shape {y : StrandId} {i : ObjId} {to : Option Place} {ps : List Pending}
    (ok : endOfLife m y i to = .ok (n, ps)) : ps = [] ∨ ∃ p w, ps = [.release p w] := by
  simp only [endOfLife] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases to with
  | none =>
    dsimp only at ok
    split at ok <;> try contradiction
    cases ok
    exact .inr ⟨_, _, rfl⟩
  | some =>
    dsimp only at ok
    repeat' split at ok
    all_goals first
      | contradiction
      | (cases ok; exact .inl rfl)

theorem soleWalk [Code C P] (c : C) (env : Env) (s : StrandId) : StepWalk c env s (Old (P := P)) Fresh where
  pending := by
    intro a n z X p es old here ok id owes _ _ _ _
    have mem : z ∈ a.strands := List.mem_of_find?_eq_some here
    have rest : ∀ o d, Pending.endOfLife o d ∈ X.pending → Pending.endOfLife o d ∈ owedAll a := fun o d h =>
      mem_owedAll.mpr ⟨z, mem, by rw [owes]; exact List.mem_cons_of_mem _ h⟩
    cases p with
    | release w walk =>
      simp only [pendingStep] at ok
      split at ok <;> try contradiction
      rename_i u ps made
      cases ok
      refine old.set (release_strands made) fun o d h => ?_
      rcases List.mem_append.mp h with h | h
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, E, _⟩ := ReplayOwed.released made
        obtain ⟨_, _, e⟩ := E.queued _ h
        cases e
        exact .inr (.inl rfl)
      · exact .inl (rest o d h)
    | endOfLife i w =>
      simp only [pendingStep] at ok
      split at ok <;> try contradiction
      rename_i u ps made
      cases ok
      refine old.set (endOfLife_strands made) fun o d h => ?_
      rcases List.mem_append.mp h with h | h
      · exfalso
        rcases life_shape made with none | ⟨_, _, e⟩
        · rw [none] at h
          cases h
        · rw [e] at h
          cases List.mem_singleton.mp h
      · exact .inl (rest o d h)
    | drop act =>
      simp only [pendingStep] at ok
      split at ok <;> try contradiction
      cases ok
      refine old.set ?_ fun o d h => .inl (rest o d h)
      rw [Machine.dropActivation_strands, Machine.emit_strands]
  row := by
    intro a r code t evs ctl y stamp h _ _
    exact h.same (by rw [Machine.noteClaims_strands, Machine.emit_strands])
  set := by
    intro a m x st h _ _ none _ _ _ _ _
    exact h.set rfl fun o d mem => absurd mem (none o d)
  emit := fun h _ _ => h.same (Machine.emit_strands _ _ _)
  ended := fun h => h.same rfl
  drop := fun h _ _ => h.same rfl
  write := fun h ok _ => h.same (lifecycleWrite_strands ok)
  counts := fun h _ _ _ _ => h.same rfl
  call := fun h _ _ => h.same (Machine.emit_strands _ _ _)
  start := by
    intro a m y o entry args dest walk h _ _ _
    refine h.more (Machine.emit_strands _ _ _) ?_
    intro t ht
    rw [List.mem_singleton.mp ht]
  launch := by
    intro a m y o site cells r i entries h _ _
    obtain ⟨B, strands, _, born, _⟩ := FrameReach.startMembers_strands y o site cells r entries m i
    exact h.more strands fun t ht => (born t ht).pending
  inOrder := fun h _ _ => h.same (OwnStep.inOrderMembers_strands _ _ _ _ _)
  create := by
    intro a m n y hs o k w v p h _ ok _ _ _
    have strands := create_strands ok
    exact h.same strands
  share := fun h ok _ _ => h.same (OwnStep.share_strands ok)
  close := by
    intro a m n y hs p d pend x st h ok _ _ owes _ _ _ _ _ _ _
    exact h.set (OwnStep.close_strands ok) fun o d mem => .inr (close_sole ok (by rw [← owes]; exact mem))
  begin := fun h ok _ => h.same (OwnStep.begin_strands ok)
  complete := by
    intro a m n y os pend x st h ok _ _ owes _ _ _ _ _
    exact h.set (OwnStep.complete_strands os ok) fun o d mem =>
      .inr (.inl (complete_sole ok o d (by rw [← owes]; exact mem)))
  reduce := fun h ok _ => h.same (OwnStep.reduceCells_strands _ ok)
  results := fun h ok _ => h.same (OwnStep.joinResults_strands _ ok)
  commit := fun h => h
  note := fun h => h.same rfl
  finish := fun h t ht o d mem => .inl (h t ht o d mem)

/-- An object that exists keeps its kind. -/
theorem unshared_kept (l : OtherStep.Life a n) {ob : Obj} (h : a.obj? o = some ob) :
    n.unshared o = a.unshared o := by
  have p := l o
  rw [h] at p
  unfold Machine.unshared
  rw [h]
  cases hn : n.obj? o with
  | none =>
    rw [hn] at p
    exact p.elim
  | some b =>
    rw [hn] at p
    have kind : b.kind = ob.kind := p.1
    simp [kind]

/-- A step of a source keeps it. -/
theorem Sound.step [Code C P] {c : C} {env : Env} {src : StepSource} (h : Sound a) (open_ : src ≠ .terminate)
    (step : stepAt c env a src = some n) : Sound n where
  frame := (FrameStep.stepAt_rel h.frame step).now
  safe := ((Reachability.walk c env src.concerns).source (Reachability.host src.concerns)
    ⟨FrameStep.Rel.refl h.frame, h.safe⟩ step).2
  other := (h.other.step step).next
  owed := h.owed.step h.safe.ids step
  sole := by
    have fresh : Fresh a n := by
      have start : Old a a := fun t ht o d mem => mem_owedAll.mpr ⟨t, ht, mem⟩
      cases src with
      | terminate => exact absurd rfl open_
      | strand s =>
        simp only [stepAt] at step
        exact (soleWalk c env s).step start step
      | host s =>
        obtain ⟨x, md, _, _, _, _, _, _, here, _, strands, _⟩ := StepQueue.host_shape step
        intro t ht o d mem
        rw [strands] at ht
        rcases mem_set ht with rfl | ⟨ht, _⟩
        · exact .inl (mem_owedAll.mpr ⟨x, List.mem_of_find?_eq_some here, mem⟩)
        · exact .inl (start t ht o d mem)
    intro o d mem un
    obtain ⟨t, ht, hd⟩ := mem_owedAll.mp mem
    rcases fresh t ht o d hd with old | none | shared
    · obtain ⟨ob, found, _⟩ := h.due old
      refine h.sole o d old ?_
      rw [← unshared_kept (h.other.step step).life found]
      exact un
    · exact none
    · rw [shared] at un
      cases un

end CleanedMachines
end Kernel
