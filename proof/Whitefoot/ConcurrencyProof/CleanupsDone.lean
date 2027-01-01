module

public import Whitefoot.ConcurrencyProof.CleanedMachines

/-!
# A machine some of whose cleanups are done

`total_of` compares a machine with one some of whose owed cleanups are done
(`Machine.CleanedReaches`): the second lacks the released roots, the handles
their values held and the lives ended (`MoreHandles.Fewer`), and each strand
whose next step is no cleanup owes the same next step (`Total`). `lined` gives
from it what the comparison of a step at both machines asks of the strand that
takes it.

What stands behind the drop of an activation in a queue is no cleanup
(`Tidy`): a drop that empties the queue completes a strand with no frame, so a
cleanup behind it would decide when the strand completes.
-/

@[expose] public section


namespace Kernel
namespace CleanupsDone

open CleanupOrder CleanupReached CleanedMachines

variable {C P : Type} {a m n q r M : Machine P} {s : StrandId} {o : ObjId} {st : Strand P}
  {before after pend : List Pending} {x : Pending} {E : ObjId → Bool} {g : MoreHandles.Gone}

/-! ## Which owed steps are cleanups -/

/-- Whether an owed step is a cleanup, `E` naming the frozen and one-word
objects. -/
def cleansUp (E : ObjId → Bool) : Pending → Bool
  | .endOfLife o _ => E o
  | .release p _ =>
    match p.root with
    | .frozen _ | .word _ => true
    | _ => false
  | .drop _ => false

theorem cleansUp_root {p : Place} {w : Owned → List ObjId} :
    cleansUp E (.release p w) = true ↔ ∃ o, IsRoot p.root o := by
  simp only [cleansUp, IsRoot]
  cases p.root <;> simp

theorem cleansUp_other {p : Place} {w : Owned → List ObjId} (no : ∀ o, ¬ IsRoot p.root o) :
    cleansUp E (.release p w) = false := by
  cases e : cleansUp E (.release p w) with
  | false => rfl
  | true =>
    obtain ⟨o, root⟩ := cleansUp_root.mp e
    exact absurd root (no o)

/-- `E` names the frozen and one-word objects of `m`. -/
def Names (E : ObjId → Bool) (m : Machine P) : Prop := ∀ o ob, m.obj? o = some ob → E o = m.unshared o

theorem Names.of (names : Names E m) (un : m.unshared o = true) : E o = true := by
  obtain ⟨ob, found, _⟩ := unshared_iff.mp un
  rw [names o ob found]
  exact un

theorem entry_is (inv : OtherStep.Inv q) (names : Names E q) {p : Pending} (mem : p ∈ owedAll q) :
    q.cleanupEntry p = cleansUp E p := by
  obtain ⟨t, ht, hp⟩ := mem_owedAll.mp mem
  have owed := inv.owes t ht p hp
  cases p with
  | drop => rfl
  | endOfLife o d =>
    obtain ⟨ob, found, _⟩ := owed
    exact (names o ob found).symm
  | release p w =>
    rcases owed with ⟨i, ob, hob, dead, zero, rfl⟩ | ⟨_, adm⟩
    · have clean := ReplayCleanup.cleanup_clean hob dead zero
      have un : q.unshared i = (ob.kind != .shared) := by simp [Machine.unshared, hob]
      show (q.cleanupObject? _).any q.unshared = _
      rw [clean, Option.any_some, un]
      cases ob.kind <;> rfl
    · have no : ∀ o, ¬ IsRoot p.root o := fun o root => by
        rw [StepQueue.refused root rfl] at adm
        cases adm
      rw [cleansUp_other no]
      cases e : q.cleanupEntry (.release p w) with
      | false => rfl
      | true =>
        obtain ⟨o, un, cl⟩ := entry_cleans e
        have cl : q.cleanupObject? p = some o := by simpa [Machine.cleans] using cl
        obtain ⟨ob, hob, kind⟩ := unshared_iff.mp un
        exact absurd (unshared_root cl hob kind) (no o)

/-- An owed release of a frozen or one-word object's root is the object's
cleanup. -/
theorem release_cleans (inv : OtherStep.Inv q) {p : Place} {w : Owned → List ObjId}
    (mem : Pending.release p w ∈ owedAll q) (root : IsRoot p.root o) :
    q.cleanupObject? p = some o ∧ q.unshared o = true := by
  obtain ⟨t, ht, hp⟩ := mem_owedAll.mp mem
  rcases inv.owes t ht _ hp with ⟨i, ob, hob, dead, zero, rfl⟩ | ⟨_, adm⟩
  · obtain ⟨rfl, kind⟩ := isRoot_kind root
    exact ⟨ReplayCleanup.cleanup_clean hob dead zero, unshared_iff.mpr ⟨ob, hob, kind⟩⟩
  · rw [StepQueue.refused root rfl] at adm
    cases adm

theorem release_entry (inv : OtherStep.Inv q) {p : Place} {w : Owned → List ObjId}
    (mem : Pending.release p w ∈ owedAll q) (root : IsRoot p.root o) :
    q.cleanupEntry (.release p w) = true := by
  obtain ⟨clean, un⟩ := release_cleans inv mem root
  exact cleans_entry un (by simp [Machine.cleans, clean])

theorem root_is {k : ObjKind} (kind : k ≠ .shared) (i : ObjId) : IsRoot (k.root i) i := by
  cases k with
  | shared => exact absurd rfl kind
  | frozen => exact .inl rfl
  | word => exact .inr rfl

/-! ## The comparison -/

/-- Machine `n` is `m` with some cleanups done, and lacks what `g` says. -/
structure Total (E : ObjId → Bool) (m n : Machine P) (g : MoreHandles.Gone) : Prop where
  fewer : MoreHandles.Fewer g n.trace m.trace n m
  entry : g.entry = cleansUp E
  /-- The handles gone are those the gone roots hold at `m`. -/
  less : ∀ o, g.less o = (g.kept.flatMap fun x => x.2.handleList).count o
  zero : ∀ r o, g.root r = true → IsRoot r o → n.outstanding o = 0
  born : ∀ o, ¬ MoreHandles.Unborn g o → m.unshared o = true
  path : ∃ os, Confluence.Path View.step (view m) os (view n)
  same : m.SameBesideCleanup n
  good : n.Cleanable
  sound : Sound n
  /-- A strand that owes no cleanup is as it was. -/
  idle : ∀ t ∈ m.strands, (∀ p ∈ t.pending, cleansUp E p = false) → t ∈ n.strands
  /-- A next step that is no cleanup is still owed next. -/
  heads : ∀ t ∈ m.strands, ∀ p ps, t.pending = p :: ps → cleansUp E p = false →
    ∃ u ∈ n.strands, u.id = t.id ∧ ∃ qs, u.pending = p :: qs

theorem fewer_unshared {T V : Array Event} (h : MoreHandles.Fewer g T V a m) (o : ObjId) :
    a.unshared o = m.unshared o := by
  unfold Machine.unshared
  rcases (h.obj o).out with ⟨ha, hb⟩ | ⟨x, y, ha, hb, l⟩ <;> rw [ha, hb]
  have kind : x.kind = y.kind := l.1
  simp [kind]

theorem fewer_known {T V : Array Event} (h : MoreHandles.Fewer g T V a m) {ob : Obj} (found : a.obj? o = some ob) :
    ∃ ob', m.obj? o = some ob' := by
  rcases (h.obj o).out with ⟨ha, _⟩ | ⟨_, y, _, hb, _⟩
  · cases found.symm.trans ha
  · exact ⟨y, hb⟩

theorem fewer_names {T V : Array Event} (h : MoreHandles.Fewer g T V a m) (names : Names E m) : Names E a := by
  intro o ob found
  obtain ⟨ob', found'⟩ := fewer_known h found
  rw [fewer_unshared h o]
  exact names o ob' found'

theorem objLess_congr {g' : MoreHandles.Gone} {u v : Option Obj} (less : g'.less o = g.less o)
    (dead : g'.dead o = g.dead o) (h : MoreHandles.ObjLess g o u v) : MoreHandles.ObjLess g' o u v := by
  cases u <;> cases v
  · trivial
  · exact h
  · exact h
  · simpa only [MoreHandles.ObjLess, less, dead] using h

theorem Total.start (good : m.Cleanable) (sound : Sound m) :
    Total E m m { root := fun _ => false, kept := [], less := fun _ => 0, dead := fun _ => false,
                  entry := cleansUp E } where
  fewer :=
    { fits := fun _ h => by cases h
      store := by
        have all : (m.store.roots.filter fun x => !((fun _ : Root => false) x.1)) = m.store.roots :=
          List.filter_eq_self.mpr fun _ _ => rfl
        exact congrArg (fun l => ({ m.store with roots := l } : Store)) all.symm
      kept := by simp [MoreHandles.goneRoots]
      obj := fun o => by
        cases m.obj? o with
        | none => trivial
        | some ob => exact ⟨rfl, rfl, rfl, rfl, by simp, fun _ => ⟨rfl, rfl⟩⟩
      strands := rfl
      core := rfl
      trace := ⟨#[], #[], by simp, by simp, rfl⟩
      kinds := fun _ no => absurd ⟨rfl, rfl, fun _ => rfl⟩ no }
  entry := rfl
  less := fun _ => rfl
  zero := fun _ _ h => by cases h
  born := fun _ no => absurd ⟨rfl, rfl, fun _ => rfl⟩ no
  path := ⟨[], .nil _⟩
  same := .refl m
  good := good
  sound := sound
  idle := fun _ ht _ => ht
  heads := fun t ht _ ps e _ => ⟨t, ht, rfl, ps, e⟩

/-! ## One more step of a cleanup -/

/-- One more gone root adds the handles its value held. -/
theorem gone_more {R : Root → Bool} {ρ : Root} {v : Held} (out : R ρ = false) (y : ObjId) :
    ∀ {L : List (Root × Held)}, (L.map (·.1)).Nodup → (ρ, v) ∈ L →
      ((L.filter fun z => R z.1 || z.1 == ρ).flatMap fun z => z.2.handleList).count y =
        ((L.filter fun z => R z.1).flatMap fun z => z.2.handleList).count y + v.handleList.count y
  | [], _, mem => by cases mem
  | z :: L, nd, mem => by
    rw [List.map_cons, List.nodup_cons] at nd
    by_cases e : z.1 = ρ
    · have here : z = (ρ, v) := by
        rcases List.mem_cons.mp mem with h | h
        · exact h.symm
        · exact absurd (List.mem_map.mpr ⟨(ρ, v), h, e.symm⟩) nd.1
      have rest : (L.filter fun z => R z.1 || z.1 == ρ) = L.filter fun z => R z.1 :=
        List.filter_congr fun u hu => by
          have ne : u.1 ≠ ρ := fun h => nd.1 (List.mem_map.mpr ⟨u, hu, h.trans e.symm⟩)
          simp [ne]
      rw [List.filter_cons_of_pos (by simp [e]), List.filter_cons_of_neg (by simp [e, out]), rest,
        List.flatMap_cons, List.count_append, here]
      exact Nat.add_comm _ _
    · have later : (ρ, v) ∈ L := by
        rcases List.mem_cons.mp mem with h | h
        · exact absurd (congrArg Prod.fst h).symm e
        · exact h
      have ih := gone_more out y nd.2 later
      by_cases gone : R z.1 = true
      · rw [List.filter_cons_of_pos (by simp [gone]), List.filter_cons_of_pos (by simp [gone]),
          List.flatMap_cons, List.flatMap_cons, List.count_append, List.count_append, ih, Nat.add_assoc]
      · rw [List.filter_cons_of_neg (by simp [gone, e]), List.filter_cons_of_neg (by simp [gone])]
        exact ih

/-- The strands compare as before: the step takes a cleanup from a queue and
puts cleanups there. -/
theorem cut_strands (k : Cut q o st before x after pend M r) (nd : (q.strands.map (·.id)).Nodup)
    (taken : g.entry x = true) (put : ∀ p ∈ pend, g.entry p = true) :
    r.strands.map (MoreHandles.strip g) = q.strands.map (MoreHandles.strip g) := by
  have queue : (before ++ (pend ++ after)).filter (fun p => !g.entry p) = st.pending.filter fun p => !g.entry p := by
    rw [k.first.queue, List.filter_append, List.filter_append, List.filter_append,
      List.filter_cons_of_neg (by simp [taken]),
      List.filter_eq_nil_iff.mpr (fun p hp => by simp [put p hp] : ∀ p ∈ pend, ¬ (!g.entry p) = true),
      List.nil_append]
  have new : MoreHandles.strip g { st with pending := before ++ (pend ++ after) } = MoreHandles.strip g st :=
    congrArg (fun l => ({ st with steps := 0, windows := [], pending := l } : Strand P)) queue
  rw [k.eq, MoreHandles.Fewer.strip_set, new, k.strands, List.map_map]
  refine List.map_congr_left fun t ht => ?_
  rw [Function.comp_apply]
  split
  · rename_i e
    have e : t.id = st.id := eq_of_beq e
    have same : t = st := Option.some.inj ((strand?_of_nodup nd ht).symm.trans
      (by rw [e]; exact strand?_of_nodup nd k.first.mem))
    rw [same]
  · rfl

theorem Total.names (h : Total E m q g) (names : Names E m) : Names E q := fewer_names h.fewer names

/-- What all cases of one more step share. -/
theorem Total.queues (h : Total E m q g) (names : Names E m) (k : Cut q o st before x after pend M r) :
    cleansUp E x = true ∧ (∀ p ∈ pend, cleansUp E p = true) ∧
      (∀ t ∈ m.strands, (∀ p ∈ t.pending, cleansUp E p = false) → t ∈ r.strands) ∧
      ∀ t ∈ m.strands, ∀ p ps, t.pending = p :: ps → cleansUp E p = false →
        ∃ u ∈ r.strands, u.id = t.id ∧ ∃ qs, u.pending = p :: qs := by
  have namesQ := h.names names
  have namesR : Names E r := by
    intro y ob found
    obtain ⟨a, ha⟩ := k.known found
    rw [k.unshared]
    exact namesQ y a ha
  have taken : cleansUp E x = true := by
    rw [← entry_is h.sound.other namesQ k.first.owed]
    exact k.first.entry
  have only : ∀ t ∈ q.strands, t.id = st.id → t = st := fun t ht e =>
    Option.some.inj ((strand?_of_nodup h.sound.safe.ids ht).symm.trans
      (by rw [e]; exact strand?_of_nodup h.sound.safe.ids k.first.mem))
  refine ⟨taken, fun p hp => ?_, fun t ht none_ => ?_, fun t ht p ps e other => ?_⟩
  · rw [← entry_is (h.sound.clean k).other namesR (k.brought hp)]
    exact k.entries p hp
  · have old := h.idle t ht none_
    refine k.there old fun id => ?_
    have no := none_ x (by
      rw [only t old id, k.first.queue]
      exact List.mem_append_right _ List.mem_cons_self)
    rw [taken] at no
    cases no
  · obtain ⟨u, hu, id, qs, eq⟩ := h.heads t ht p ps e other
    by_cases here : u.id = st.id
    · rw [only u hu here, k.first.queue] at eq
      cases before with
      | nil =>
        injection eq with head _
        rw [head, other] at taken
        cases taken
      | cons b bs =>
        injection eq with head _
        exact ⟨_, k.here, here.symm.trans id, bs ++ (pend ++ after), by rw [← head]; rfl⟩
    · exact ⟨u, k.there hu here, id, qs, eq⟩

theorem Total.clean (h : Total E m q g) (good : m.Cleanable) (names : Names E m)
    (k : Cut q o st before x after pend M r) : ∃ g', Total E m r g' := by
  obtain ⟨taken, put, idle, heads⟩ := h.queues names k
  have cores : MoreHandles.core r = MoreHandles.core m := by
    refine Eq.trans ?_ (k.core.trans h.fewer.core)
    rw [k.eq]
    rfl
  have strands : ∀ {g' : MoreHandles.Gone}, g'.entry = g.entry →
      r.strands.map (MoreHandles.strip g') = m.strands.map (MoreHandles.strip g') := by
    intro g' e
    have both : MoreHandles.strip (P := P) g' = MoreHandles.strip g := by
      funext t
      simp only [MoreHandles.strip, e]
    rw [both, cut_strands k h.sound.safe.ids (by rw [h.entry]; exact taken) (by rw [h.entry]; exact put)]
    exact h.fewer.strands
  have stores : r.store = M.store := by
    rw [k.eq]
    rfl
  have objs : ∀ y, r.obj? y = (view r).obj y := fun _ => rfl
  have path : ∃ os, Confluence.Path View.step (view m) os (view r) := by
    obtain ⟨os, p⟩ := h.path
    exact ⟨os ++ [o], p.append (.cons _ _ _ _ _ k.view (.nil _))⟩
  have unM : ∀ {y ob}, q.obj? y = some ob → ob.kind ≠ .shared → m.unshared y = true := by
    intro y ob found kind
    rw [← fewer_unshared h.fewer y]
    exact unshared_iff.mpr ⟨ob, found, kind⟩
  rcases k.act with ⟨ob, walk, at', _, viewed, storeM, _⟩ | ⟨ob, walk, v, at', _, viewed, storeM, _⟩
  · have born : ∀ y, ¬ MoreHandles.Unborn { g with dead := fun y => g.dead y || y == o } y → m.unshared y = true := by
      intro y no
      by_cases e : y = o
      · rw [e]
        exact unM at'.obj at'.kind
      · exact h.born y fun ⟨less, dead, root⟩ => no ⟨less, by simp [dead, e], root⟩
    refine ⟨{ g with dead := fun y => g.dead y || y == o }, {
      fewer := {
        fits := h.fewer.fits
        store := stores.trans (storeM.trans h.fewer.store)
        kept := h.fewer.kept
        obj := fun y => ?_
        strands := strands rfl
        core := cores
        trace := ⟨#[], #[], by simp, by simp, rfl⟩
        kinds := fun y no _ => by
          show g.entry _ = true
          rw [h.entry]
          exact names.of (born y no) }
      entry := h.entry
      less := h.less
      zero := fun ρ i gone root => k.handles_zero (h.zero ρ i gone root)
      born := born
      path := path
      same := h.same.trans k.same
      good := k.good
      sound := h.sound.clean k
      idle := idle
      heads := heads }⟩
    have l := h.fewer.obj y
    rw [objs, viewed, View.afterEnd_obj]
    by_cases e : y = o
    · subst e
      have found : q.obj? y = some ob := at'.obj
      rw [ite_eq_left rfl]
      rw [found] at l
      cases hm : m.obj? y with
      | none =>
        rw [hm] at l
        exact l.elim
      | some b =>
        rw [hm] at l
        obtain ⟨l₁, l₂, l₃, l₄, _, _⟩ := l
        exact ⟨l₁, l₂, l₃, l₄, by simp, fun shared => absurd (l₁.trans shared) at'.kind⟩
    · rw [ite_eq_right e]
      exact objLess_congr (g := g) rfl (by simp [e]) l
  · -- The root the step releases is one `m` has too.
    have held : q.store.root? (ob.kind.root o) = some v := at'.root
    have out : g.root (ob.kind.root o) = false := by
      cases gone : g.root (ob.kind.root o) with
      | false => rfl
      | true =>
        rw [h.fewer.store, MoreHandles.root?_gone _ gone] at held
        cases held
    rw [h.fewer.store, MoreHandles.root?_without _ out] at held
    have counts : ∀ y, (ReplayOwed.walked walk v).count y = v.handleList.count y := fun y => at'.perm.count_eq y
    have born : ∀ y, ¬ MoreHandles.Unborn
        { root := fun ρ => g.root ρ || ρ == ob.kind.root o
          kept := MoreHandles.goneRoots (fun ρ => g.root ρ || ρ == ob.kind.root o) m.store
          less := fun y => g.less y + v.handleList.count y
          dead := g.dead
          entry := g.entry } y → m.unshared y = true := by
      intro y no
      by_cases e : y = o
      · rw [e]
        exact unM at'.obj at'.kind
      · by_cases hy : y ∈ ReplayOwed.walked walk v
        · obtain ⟨ob', found, _, kind, _⟩ := at'.handle (goodView h.good) hy
          exact unM found kind
        · refine h.born y fun ⟨less, dead, root⟩ => no ⟨?_, dead, fun κ => ?_⟩
          · show g.less y + v.handleList.count y = 0
            rw [less, ← counts y, List.count_eq_zero.mpr hy]
          · show (g.root (κ.root y) || κ.root y == ob.kind.root o) = false
            rw [root κ]
            simpa using View.root_ne e
    refine ⟨{ root := fun ρ => g.root ρ || ρ == ob.kind.root o
              kept := MoreHandles.goneRoots (fun ρ => g.root ρ || ρ == ob.kind.root o) m.store
              less := fun y => g.less y + v.handleList.count y
              dead := g.dead
              entry := g.entry }, {
      fewer := {
        fits := fun ρ gone => ?_
        store := ?_
        kept := rfl
        obj := fun y => ?_
        strands := strands rfl
        core := cores
        trace := ⟨#[], #[], by simp, by simp, rfl⟩
        kinds := fun y no _ => by
          show g.entry _ = true
          rw [h.entry]
          exact names.of (born y no) }
      entry := h.entry
      less := fun y => ?_
      zero := fun ρ i gone root => ?_
      born := born
      path := path
      same := h.same.trans k.same
      good := k.good
      sound := h.sound.clean k
      idle := idle
      heads := heads }⟩
    · have gone : (g.root ρ || ρ == ob.kind.root o) = true := gone
      rcases Bool.or_eq_true_iff.mp gone with old | new
      · exact h.fewer.fits ρ old
      · rw [eq_of_beq new]
        exact ⟨o, root_is at'.kind o⟩
    · have roots : (m.store.roots.filter fun z => !g.root z.1).filter (·.1 != ob.kind.root o) =
          m.store.roots.filter fun z => !(g.root z.1 || z.1 == ob.kind.root o) := by
        rw [List.filter_filter]
        refine List.filter_congr fun z _ => ?_
        cases g.root z.1 <;> simp [bne]
      rw [stores, storeM, h.fewer.store]
      exact congrArg (fun l => ({ m.store with roots := l } : Store)) roots
    · have l := h.fewer.obj y
      rw [objs, viewed, View.afterRelease_obj, counts y]
      show MoreHandles.ObjLess _ y ((q.obj? y).map _) _
      cases hq : q.obj? y with
      | none =>
        rw [hq] at l
        cases hm : m.obj? y with
        | none => trivial
        | some b =>
          rw [hm] at l
          exact l.elim
      | some c =>
        rw [hq] at l
        cases hm : m.obj? y with
        | none =>
          rw [hm] at l
          exact l.elim
        | some b =>
          rw [hm] at l
          obtain ⟨l₁, l₂, l₃, l₄, l₅, l₆⟩ := l
          have few : v.handleList.count y = 0 ∨ (c.kind ≠ .shared ∧ v.handleList.count y ≤ c.handles) := by
            by_cases hy : y ∈ ReplayOwed.walked walk v
            · obtain ⟨ob', found, _, kind, most⟩ := at'.handle (goodView h.good) hy
              obtain rfl := Option.some.inj (hq.symm.trans found)
              exact .inr ⟨kind, by rw [← counts y]; exact most⟩
            · exact .inl (by rw [← counts y]; exact List.count_eq_zero.mpr hy)
          refine ⟨l₁, l₂, ?_, ?_, l₅, fun shared => ?_⟩
          · show b.handles = c.handles - v.handleList.count y + (g.less y + v.handleList.count y)
            omega
          · show c.ended + v.handleList.count y = b.ended + (g.less y + v.handleList.count y)
            omega
          · obtain ⟨none_, alive⟩ := l₆ shared
            refine ⟨?_, alive⟩
            show g.less y + v.handleList.count y = 0
            rcases few with zero | ⟨kind, _⟩
            · omega
            · exact absurd (l₁.trans shared) kind
    · have old := h.less y
      rw [← h.fewer.kept] at old
      show g.less y + v.handleList.count y = _
      rw [old]
      exact (gone_more out y good.distinct.roots (StrandLocal.mem_of_root? held)).symm
    · have gone : (g.root ρ || ρ == ob.kind.root o) = true := gone
      rcases Bool.or_eq_true_iff.mp gone with old | new
      · exact k.handles_zero (h.zero ρ i old root)
      · rw [eq_of_beq new] at root
        obtain ⟨rfl, _⟩ := isRoot_kind root
        refine k.handles_zero ?_
        have found : q.obj? o = some ob := at'.obj
        rw [outstanding_some found]
        exact at'.zero

/-! ## Whole cleanups -/

theorem Total.at_ (h : Total E m q g) (good : m.Cleanable) (names : Names E m) (step : q.cleanAt s = some r) :
    ∃ g', Total E m r g' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, k⟩ := cut h.good step
  exact h.clean good names k

theorem first_find (f : First q st before x after) : st.pending.find? q.cleanupEntry = some x := by
  rw [f.queue, List.find?_append, List.find?_eq_none.mpr fun p hp => by simp [f.plain p hp], Option.none_or,
    List.find?_cons_of_pos f.entry]

/-- A list has one first element that `f` admits. -/
theorem first_one {f : Pending → Bool} {x y : Pending} : ∀ {as bs as' bs' : List Pending},
    (∀ p ∈ as, f p = false) → f x = true → (∀ p ∈ bs, f p = false) → f y = true →
    as ++ x :: as' = bs ++ y :: bs' → as = bs ∧ x = y ∧ as' = bs'
  | [], [], _, _, _, _, _, _, e => by
    injection e with h t
    exact ⟨rfl, h, t⟩
  | [], b :: bs, _, _, _, hx, hb, _, e => by
    injection e with h _
    rw [h, hb b List.mem_cons_self] at hx
    cases hx
  | a :: as, [], _, _, ha, _, _, hy, e => by
    injection e with h _
    rw [← h, ha a List.mem_cons_self] at hy
    cases hy
  | a :: as, b :: bs, _, _, ha, hx, hb, hy, e => by
    injection e with h t
    obtain ⟨one, two, three⟩ := first_one (fun p hp => ha p (List.mem_cons_of_mem _ hp)) hx
      (fun p hp => hb p (List.mem_cons_of_mem _ hp)) hy t
    exact ⟨by rw [h, one], two, three⟩

/-- Before the first cleanup of a queue stands no release of a frozen or
one-word object's root. -/
theorem before_rootless (inv : OtherStep.Inv q) (f : First q st before x after) : Rootless before := by
  intro p w i mem root
  have entry := release_entry inv (mem_owedAll.mpr ⟨st, f.mem, by
    rw [f.queue]
    exact List.mem_append_left _ mem⟩) root
  rw [f.plain _ mem] at entry
  cases entry

theorem after_rootless (rooted : Rooted q.trace st) (f : First q st before x after) : Rootless after := by
  intro p w i mem root
  obtain ⟨b, a, eq⟩ := List.append_of_mem mem
  have no := (rooted (before ++ x :: b) a p w i (by rw [f.queue, eq, List.append_assoc]; rfl) root).1
  cases (List.append_eq_nil_iff.mp no).2

/-- The step of a release brings only ends of life. -/
theorem release_brings (k : Cut q o st before x after pend M r) (rel : ∀ i d, x ≠ .endOfLife i d) :
    Rootless pend := by
  rcases k.act with ⟨_, _, _, e, _⟩ | ⟨_, _, _, _, _, _, _, made⟩
  · exact absurd e (rel _ _)
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, queued, _⟩ := ReplayOwed.released made
    refine ends_rootless fun p hp => ?_
    obtain ⟨y, _, e⟩ := queued.queued p hp
    exact ⟨_, _, e⟩

/-- A whole cleanup leaves no release of a frozen or one-word object's root
behind another step of a queue. -/
theorem rooted_object (sound : Sound q) (good : q.Cleanable) (rooted : ∀ t ∈ q.strands, Rooted q.trace t)
    (step : q.cleanObject s = some r) : ∀ t ∈ r.strands, Rooted r.trace t := by
  unfold Machine.cleanObject at step
  obtain ⟨st, look, step⟩ := Option.bind_eq_some_iff.mp step
  split at step
  · rename_i i d first
    obtain ⟨u, one, two⟩ := Option.bind_eq_some_iff.mp step
    obtain ⟨st₁, b₁, x₁, a₁, p₁, o₁, M₁, look₁, id₁, k₁⟩ := cut good one
    obtain rfl := Option.some.inj (look.symm.trans look₁)
    have isEnd := Option.some.inj ((first_find k₁.first).symm.trans first)
    have free := before_rootless sound.other k₁.first
    have rest := after_rootless (rooted _ k₁.first.mem) k₁.first
    obtain ⟨w, eq⟩ : ∃ w, p₁ = [w] := by
      rcases k₁.act with ⟨ob, walk, at', _, _, _, made⟩ | ⟨_, _, _, _, e, _⟩
      · have life := lifeMakes good.recorded st.id at'.obj at'.live at'.walks
        rw [made] at life
        injection life with both
        exact ⟨_, congrArg Prod.snd both⟩
      · rw [isEnd] at e
        cases e
    subst eq
    have sound₁ := sound.clean k₁
    obtain ⟨st₂, b₂, x₂, a₂, p₂, o₂, M₂, look₂, id₂, k₂⟩ := cut k₁.good two
    have same : st₂ = { st with pending := b₁ ++ ([w] ++ a₁) } := by
      refine Option.some.inj (look₂.symm.trans ?_)
      rw [← id₁]
      exact strand?_of_nodup sound₁.safe.ids k₁.here
    have queue : b₁ ++ w :: a₁ = b₂ ++ x₂ :: a₂ := by
      have e := k₂.first.queue
      rw [same] at e
      exact e
    obtain ⟨rfl, rfl, rfl⟩ := first_one (f := u.cleanupEntry)
      (fun p hp => by
        rw [k₁.entry p (mem_owedAll.mpr ⟨st, k₁.first.mem, by
          rw [k₁.first.queue]
          exact List.mem_append_left _ hp⟩)]
        exact k₁.first.plain p hp)
      (k₁.entries w List.mem_cons_self) k₂.first.plain k₂.first.entry queue
    have isRelease : ∀ i d, w ≠ .endOfLife i d := by
      intro i d e
      rcases k₁.act with ⟨ob, walk, at', _, _, _, made⟩ | ⟨_, _, _, _, e', _⟩
      · have life := lifeMakes good.recorded st.id at'.obj at'.live at'.walks
        rw [made] at life
        injection life with both
        have both := congrArg Prod.snd both
        injection both with both _
        rw [e] at both
        cases both
      · rw [isEnd] at e'
        cases e'
    have brought := release_brings k₂ isRelease
    intro t ht
    rcases k₂.mem_new ht with rfl | ⟨old, ne⟩
    · exact Rootless.rooted (free.append (brought.append rest))
    · rcases k₁.mem_new old with rfl | ⟨older, ne'⟩
      · exact absurd (by rw [same]) ne
      · refine (rooted t older).moved ?_
        rw [k₂.events_other ne, k₁.events_other ne']
  · rename_i other
    obtain ⟨st₁, b₁, x₁, a₁, p₁, o₁, M₁, look₁, _, k₁⟩ := cut good step
    obtain rfl := Option.some.inj (look.symm.trans look₁)
    have found := first_find k₁.first
    have brought := release_brings k₁ fun i d e => other i d (by rw [found, e])
    intro t ht
    rcases k₁.mem_new ht with rfl | ⟨old, ne⟩
    · exact Rootless.rooted ((before_rootless sound.other k₁.first).append
        (brought.append (after_rootless (rooted _ k₁.first.mem) k₁.first)))
    · refine (rooted t old).moved ?_
      rw [k₁.events_other ne]

/-- A machine and one some of whose cleanups are done. -/
theorem total_of (sound : Sound m) (good : m.Cleanable) (names : Names E m) (rooted : ∀ t ∈ m.strands, Rooted m.trace t)
    (chain : m.CleanedReaches n) :
    (∃ g, Total E m n g) ∧ ∀ t ∈ n.strands, Rooted n.trace t := by
  have go : ∀ {q n : Machine P}, q.CleanedReaches n → (∃ g, Total E m q g) → (∀ t ∈ q.strands, Rooted q.trace t) →
      (∃ g, Total E m n g) ∧ ∀ t ∈ n.strands, Rooted n.trace t := by
    intro q n chain
    induction chain with
    | refl q => exact fun h k => ⟨h, k⟩
    | step q q₁ n s step _ ih =>
      rintro ⟨g, h⟩ rooted
      refine ih ?_ (rooted_object h.sound h.good rooted step)
      unfold Machine.cleanObject at step
      obtain ⟨st, _, step⟩ := Option.bind_eq_some_iff.mp step
      split at step
      · obtain ⟨u, one, two⟩ := Option.bind_eq_some_iff.mp step
        obtain ⟨g₁, h₁⟩ := h.at_ good names one
        exact h₁.at_ good names two
      · exact h.at_ good names step
  exact go chain ⟨_, Total.start good sound⟩ rooted

/-! ## What stands behind a drop -/

/-- Behind a drop stands no end of life and no release of a frozen or one-word
object's root; and no end of life gives its value to such a root. -/
structure Neat (ps : List Pending) : Prop where
  tail : ∀ b act a, ps = b ++ .drop act :: a → NoLifeOwed a ∧ Rootless a
  dest : ∀ o d, Pending.endOfLife o (some d) ∈ ps → ∀ i, ¬ IsRoot d.root i

/-- Every queue of the machine is `Neat`. -/
def Tidy (m : Machine P) : Prop := ∀ t ∈ m.strands, Neat t.pending

theorem neat_quiet {ps : List Pending} (quiet : NoLifeOwed ps) (free : Rootless ps) : Neat ps where
  tail := by
    intro b act a e
    have sub : ∀ p ∈ a, p ∈ ps := fun p hp => by
      rw [e]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ hp)
    exact ⟨fun o d mem => quiet o d (sub _ mem), fun p w o mem => free p w o (sub _ mem)⟩
  dest := fun o d mem => absurd mem (quiet o _)

theorem neat_nil : Neat [] := neat_quiet (fun _ _ h => by cases h) rootless_nil

theorem Neat.rest {p : Pending} {ps : List Pending} (h : Neat (p :: ps)) : Neat ps where
  tail := fun b act a e => h.tail (p :: b) act a (by rw [e]; rfl)
  dest := fun o d mem => h.dest o d (List.mem_cons_of_mem _ mem)

theorem Neat.behind {ps qs : List Pending} (h : Neat qs) (drop : ∀ act, Pending.drop act ∉ ps)
    (dest : ∀ o d, Pending.endOfLife o (some d) ∈ ps → ∀ i, ¬ IsRoot d.root i) : Neat (ps ++ qs) where
  tail := by
    intro b act a e
    rcases List.append_eq_append_iff.mp e with ⟨b', _, eq⟩ | ⟨c, eq, eq'⟩
    · exact h.tail b' act a eq
    · cases c with
      | nil => exact h.tail [] act a eq'.symm
      | cons z c =>
        injection eq' with head _
        refine absurd ?_ (drop act)
        rw [eq, head]
        exact List.mem_append_right _ List.mem_cons_self
  dest := fun o d mem => (List.mem_append.mp mem).elim (dest o d) (h.dest o d)

theorem neat_ends {ps : List Pending} (ends : ∀ p ∈ ps, ∃ o r, p = .endOfLife o r)
    (dest : ∀ o d, Pending.endOfLife o (some d) ∈ ps → ∀ i, ¬ IsRoot d.root i) : Neat ps := by
  have h := neat_nil.behind (ps := ps) (fun act mem => by
    obtain ⟨_, _, e⟩ := ends _ mem
    cases e) dest
  rwa [List.append_nil] at h

/-- A close gives an object's value to the place it names, which a write
reaches. -/
theorem close_dest {y : StrandId} {hs : List ObjId} {p d e : Place} {ps : List Pending}
    (ok : Kernel.close m y hs p d = .ok (n, ps)) (mem : Pending.endOfLife o (some e) ∈ ps) :
    ∀ i, ¬ IsRoot e.root i := by
  simp only [Kernel.close] at ok
  split at ok
  · rename_i _ admitted _ _
    have same : e = d := by
      unfold endHandle at ok
      split at ok
      · cases ok
      · split at ok
        · cases ok
        · dsimp only at ok
          split at ok
          · cases ok
            injection List.mem_singleton.mp mem with _ eq
            split at eq
            · exact Option.some.inj eq
            · cases eq
          · cases ok
            cases mem
    subst same
    intro i root
    rcases root with root | root <;> simp [Access.admitted, root] at admitted
  all_goals cases ok

theorem Tidy.same (h : Tidy m) (e : n.strands = m.strands) : Tidy n := by
  intro t ht
  rw [e] at ht
  exact h t ht

theorem Tidy.more (h : Tidy m) {B : List (Strand P)} (e : n.strands = m.strands ++ B)
    (none_ : ∀ t ∈ B, t.pending = []) : Tidy n := by
  intro t ht
  rw [e] at ht
  rcases List.mem_append.mp ht with ht | ht
  · exact h t ht
  · rw [none_ t ht]
    exact neat_nil

theorem Tidy.set (h : Tidy m) (e : n.strands = m.strands) {X : Strand P} (new : Neat X.pending) :
    Tidy (n.setStrand X) := by
  intro t ht
  rcases mem_set ht with rfl | ⟨ht, _⟩
  · exact new
  · rw [e] at ht
    exact h t ht

theorem tidyWalk [Code C P] (c : C) (env : Env) (s : StrandId) :
    StepWalk c env s (fun _ (m : Machine P) => Tidy m) where
  pending := by
    intro a n z X p es h here ok _ owes _ _ _ _
    have whole : Neat (p :: X.pending) := by
      rw [← owes]
      exact h z (List.mem_of_find?_eq_some here)
    have rest := whole.rest
    cases p with
    | release w walk =>
      simp only [pendingStep] at ok
      split at ok <;> try contradiction
      rename_i u ps made
      cases ok
      obtain ⟨_, _, _, _, _, _, _, _, _, _, queued, _⟩ := ReplayOwed.released made
      refine h.set (release_strands made) (rest.behind (fun act mem => ?_) fun o d mem => ?_)
      · obtain ⟨_, _, e⟩ := queued.queued _ mem
        cases e
      · obtain ⟨_, _, e⟩ := queued.queued _ mem
        cases e
    | endOfLife i w =>
      simp only [pendingStep] at ok
      split at ok <;> try contradiction
      rename_i u ps made
      cases ok
      refine h.set (endOfLife_strands made) (rest.behind (fun act mem => ?_) fun o d mem => ?_) <;>
        rcases life_shape made with none_ | ⟨_, _, e⟩
      · rw [none_] at mem
        cases mem
      · rw [e] at mem
        cases List.mem_singleton.mp mem
      · rw [none_] at mem
        cases mem
      · rw [e] at mem
        cases List.mem_singleton.mp mem
    | drop act =>
      simp only [pendingStep] at ok
      split at ok <;> try contradiction
      cases ok
      refine h.set ?_ rest
      rw [Machine.dropActivation_strands, Machine.emit_strands]
  row := by
    intro a r code t evs ctl y stamp h _ _
    exact h.same (by rw [Machine.noteClaims_strands, Machine.emit_strands])
  set := fun h _ _ quiet _ admitted _ _ _ => h.set rfl (neat_quiet quiet (admitted_rootless admitted))
  emit := fun h _ _ => h.same (Machine.emit_strands _ _ _)
  ended := fun h => h.same rfl
  drop := fun h _ _ => h.same rfl
  write := fun h ok _ => h.same (lifecycleWrite_strands ok)
  guardReturn := by
    intro a m n x st g f eff es h _ _ _ _ _ empty _ _ _ _ _ _ _ ok t ht
    rcases StepWalk.finish_pending empty ok t ht with old | free
    · exact h t old
    · rw [free]
      exact neat_nil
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
    refine h.set (OwnStep.close_strands ok) ?_
    rw [owes]
    exact neat_ends (close_ends ok) fun _ _ mem => close_dest ok mem
  begin := fun h ok _ => h.same (OwnStep.begin_strands ok)
  complete := by
    intro a m n y os pend x st h ok _ _ owes _ _ _ _ _
    refine h.set (OwnStep.complete_strands os ok) ?_
    rw [owes]
    exact neat_ends (complete_ends ok) fun o d mem => by cases complete_sole ok o _ mem
  reduce := fun h ok _ => h.same (OwnStep.reduceCells_strands _ ok)
  results := fun h ok _ => h.same (OwnStep.joinResults_strands _ ok)
  commit := fun h => h.same rfl
  note := fun h => h.same rfl

theorem tidyHost (s : StrandId) : HostWalk s (fun _ (m : Machine P) => Tidy m) where
  mark := fun h => h.same rfl
  produced := by
    intro a m x md here _ look strands _
    exact here.set strands (here x (List.mem_of_find?_eq_some look))
  hostEnded := fun h => h.same rfl

theorem tidy_reaches [Code C P] {c : C} {env : Env} (reach : Reaches c env (Machine.start c) m) : Tidy m := by
  refine reaches_invariant Tidy ?_ (fun m m' src _ h step =>
    (tidyWalk c env src.concerns).source (tidyHost src.concerns) h step) reach
  intro t ht
  simp only [Machine.start, Machine.startAt, List.mem_singleton] at ht
  rw [ht]
  exact neat_nil

/-! ## The strand that steps -/

/-- The next step of a strand that is no cleanup is owed next at both
machines. -/
theorem Total.lined (h : Total E m n g) (tidy : Tidy m) (good : m.Cleanable) (sound : Sound m) (names : Names E m)
    (idle : m.cleansNext s = false) (x y : Strand P) (hx : n.strand? s = some x) (hy : m.strand? s = some y) :
    MoreHandles.Lined g x y := by
  have my : y ∈ m.strands := List.mem_of_find?_eq_some hy
  have idx := StepWalk.found_id hx
  have idy := StepWalk.found_id hy
  have only : ∀ u ∈ n.strands, u.id = y.id → u = x := fun u hu e =>
    Option.some.inj ((strand?_of_nodup h.sound.safe.ids hu).symm.trans (by rw [e, idy]; exact hx))
  have shown : ∀ ρ : Root, (∀ i, ¬ IsRoot ρ i) → g.root ρ = false := by
    intro ρ no
    cases gone : g.root ρ with
    | false => rfl
    | true =>
      obtain ⟨i, root⟩ := h.fewer.fits ρ gone
      exact absurd root (no i)
  cases owes : y.pending with
  | nil =>
    have same := only y (h.idle y my (by rw [owes]; intro p hp; cases hp)) rfl
    exact .inl ⟨by rw [← same]; exact owes, owes⟩
  | cons p ps =>
    have active : y.completed = false := by
      cases done : y.completed with
      | false => rfl
      | true =>
        rw [good.done y my done] at owes
        cases owes
    have other : cleansUp E p = false := by
      rw [← entry_is sound.other names (mem_owedAll.mpr ⟨y, my, by rw [owes]; exact List.mem_cons_self⟩)]
      simpa [Machine.cleansNext, hy, active, owes] using idle
    obtain ⟨u, hu, id, qs, queue⟩ := h.heads y my p ps owes other
    obtain rfl := only u hu id
    refine .inr ⟨p, qs, ps, queue, owes, by rw [h.entry]; exact other, ?_, fun act e => ?_⟩
    · cases p with
      | drop => trivial
      | release p w =>
        refine shown p.root fun i root => ?_
        rw [cleansUp_root.mpr ⟨i, root⟩] at other
        cases other
      | endOfLife i d =>
        intro d' e
        subst e
        exact shown d'.root ((tidy y my).dest i d' (by rw [owes]; exact List.mem_cons_self))
    · -- Behind a drop no cleanup stands, so the queue is as it was.
      subst e
      obtain ⟨quiet, free⟩ := (tidy y my).tail [] act ps owes
      have same := only y (h.idle y my fun p hp => by
        rw [owes] at hp
        rcases List.mem_cons.mp hp with rfl | hp
        · rfl
        · cases p with
          | drop => rfl
          | release p w => exact cleansUp_other fun i => free p w i hp
          | endOfLife i d => exact absurd hp (quiet i d)) rfl
      rw [← same, owes] at queue
      injection queue with _ tail
      rw [tail]

/-- A strand whose next step is no cleanup owes none next where some are
done. -/
theorem Total.idle_after (h : Total E m n g) (names : Names E m)
    (lined : ∀ x y, n.strand? s = some x → m.strand? s = some y → MoreHandles.Lined g x y) :
    n.cleansNext s = false := by
  unfold Machine.cleansNext
  rcases h.fewer.lookup s with ⟨none_, _⟩ | ⟨y, k, _, ps, hx, hy, _⟩
  · rw [none_]
  · rw [hx]
    rcases lined _ _ hx hy with ⟨none_, _⟩ | ⟨p, qs, _, queue, _, other, _⟩
    · have none_ : ps = [] := none_
      dsimp only
      rw [none_]
      simp
    · have queue : ps = p :: qs := queue
      dsimp only
      have mem : p ∈ owedAll n := mem_owedAll.mpr ⟨_, List.mem_of_find?_eq_some hx, by
        show p ∈ ps
        rw [queue]
        exact List.mem_cons_self⟩
      have entry := entry_is h.sound.other (h.names names) mem
      rw [h.entry] at other
      rw [queue, List.head?_cons, Option.any_some, entry, other, Bool.and_false]

end CleanupsDone
end Kernel
