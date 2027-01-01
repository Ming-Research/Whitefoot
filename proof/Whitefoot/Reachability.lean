module

public import Whitefoot.ConcurrencyProof.OwnStep
public import Whitefoot.OwnProofs.HandleCount

/-! # Identities and object lifetimes along a run

The frame proof reserves origins, including those of members that run in
order. Here we use those reservations at each insertion into the store.
For each object we bound ends already recorded and ends still owed separately.
The latter count includes the ends a release has built but has yet to install.
-/

@[expose] public section


namespace Kernel
namespace Reachability

open FrameStep

variable {C P : Type} {a m n : Machine P} {s y : StrandId} {o : ObjId}
  {q : ObjId → Nat} {ps : List Pending} {x st : Strand P}

def Clean (t : Store) : Prop := HandleCount.Unique t ∧ t.acts.Nodup

theorem Clean.set {t : Store} (h : Clean t) (r : Root) (v : Option Held) :
    Clean (t.setRoot r v) :=
  ⟨HandleCount.unique_set h.1 r v, by rw [setRoot_acts]; exact h.2⟩

theorem Clean.put {t u : Store} {p : Place} {v : Option Held} (h : Clean t)
    (ok : t.put p v = some u) : Clean u := by
  obtain ⟨_, rfl, _⟩ := FrameStep.put_root ok
  exact h.set _ _

theorem Clean.bind {t : Store} {act : ActId} (h : Clean t) (fresh : act ∉ t.acts)
    (args : List (String × Held)) : Clean (bindArgs t act args) := by
  have base : Clean (t.beginActivation act) := ⟨h.1, List.nodup_cons.mpr ⟨fresh, h.2⟩⟩
  unfold bindArgs
  generalize t.beginActivation act = u at base ⊢
  clear h fresh
  induction args generalizing u with
  | nil => exact base
  | cons p rest ih => exact ih _ (base.set (.binding act p.1) (some p.2))

theorem Clean.drop {t : Store} (h : Clean t) (act : ActId) : Clean (t.dropActivation act) :=
  ⟨HandleCount.drop_unique h.1 act, List.Pairwise.sublist List.filter_sublist h.2⟩

theorem Clean.row {r : StrandReach} (code : Row P) {t u : Store} {acc es : List RowEvent}
    {ctl : Control P} (h : Clean t) (ok : execRow r code t acc = .ok u es ctl) : Clean u := by
  induction code generalizing t acc with
  | read p k ih =>
    simp only [execRow] at ok
    split at ok
    · exact ih _ h ok
    · cases ok
  | consume p k mark ih =>
    simp only [execRow] at ok
    split at ok
    · rename_i _ _ _ _ put
      exact ih _ (h.put put) ok
    · cases ok
  | write p v next ih =>
    simp only [execRow] at ok
    split at ok
    · rename_i _ _ put
      exact ih (h.put put) ok
    · cases ok
  | claim p update k ih =>
    simp only [execRow] at ok
    split at ok
    · split at ok
      · exact ih _ h ok
      · split at ok
        · rename_i _ put
          exact ih _ (h.put put) ok
        · cases ok
    · cases ok
  | outside => cases ok
  | finish => cases ok; exact h

/-! ## Ends owed and ends recorded -/

def due (ps : List Pending) (o : ObjId) : Nat :=
  (ps.filter fun p => match p with
    | .endOfLife i _ => i == o
    | _ => false).length

theorem due_append (xs ys : List Pending) (o : ObjId) :
    due (xs ++ ys) o = due xs o + due ys o := by simp [due, List.filter_append]

theorem due_zero (h : NoLifeOwed ps) (o : ObjId) : due ps o = 0 := by
  unfold due
  rw [List.filter_eq_nil_iff.mpr (by
    intro p hp
    cases p with
    | endOfLife i r =>
      by_cases e : i = o
      · subst i; exact (h o r hp).elim
      · simp [e]
    | _ => simp)]
  rfl

def total (xs : List (Strand P)) (o : ObjId) : Nat :=
  (xs.map fun x => due x.pending o).sum

theorem total_cons (x : Strand P) (xs : List (Strand P)) (o : ObjId) :
    total (x :: xs) o = due x.pending o + total xs o := by simp [total]

theorem due_le {xs : List (Strand P)} (hx : x ∈ xs) (o : ObjId) : due x.pending o ≤ total xs o := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rw [total_cons]
    rcases List.mem_cons.mp hx with rfl | mem
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih mem) (Nat.le_add_left _ _)

theorem unchanged {xs : List (Strand P)} (absent : st.id ∉ xs.map Strand.id) :
    (xs.map fun z => if z.id == st.id then st else z) = xs := by
  refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
  intro z hz
  have ne : z.id ≠ st.id := fun e => absent (List.mem_map.mpr ⟨z, hz, e⟩)
  simp [ne]

/-- Replacement removes the old queue exactly once. -/
theorem replace_total {xs : List (Strand P)} (nd : (xs.map Strand.id).Nodup)
    (hx : xs.find? (·.id == st.id) = some x) (o : ObjId) :
    total (xs.map fun z => if z.id == st.id then st else z) o + due x.pending o =
      total xs o + due st.pending o := by
  induction xs with
  | nil => cases hx
  | cons z zs ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rw [List.find?_cons] at hx
    rw [List.map_cons, total_cons, total_cons]
    by_cases e : z.id = st.id
    · have eq : z = x := by simpa [e] using hx
      subst x
      rw [unchanged (st := st) (xs := zs) (by rw [← e]; exact nd.1)]
      simp [e, Nat.add_comm, Nat.add_left_comm]
    · have he : (z.id == st.id) = false := by simp [e]
      simp only [he, Bool.false_eq_true, ↓reduceIte] at hx ⊢
      have := ih nd.2 hx
      omega

def ended (t : List Event) (o : ObjId) : Nat :=
  (t.filter fun e => match e.kind with
    | .endOfLife i _ => i == o
    | _ => false).length

def live : Option Obj → Nat
  | some v => if v.live then 1 else 0
  | none => 0

def dead : Option Obj → Nat
  | some v => if v.live then 0 else 1
  | none => 0

def positive : Option Obj → Nat
  | some v => if v.handles = 0 then 0 else 1
  | none => 0

/-- Only a dead object can have a recorded end. A live object can owe
one end, and only once its last handle has gone. An absent object has
neither kind of end. -/
def Balance (v : Option Obj) (e p : Nat) : Prop :=
  e ≤ dead v ∧ p + positive v ≤ live v

/-- The queue count is a parameter so a batch of handle ends can be
accounted for before the stepping strand receives its new queue. -/
def Facts (m : Machine P) (q : ObjId → Nat) : Prop :=
  Clean m.store ∧ (m.strands.map Strand.id).Nodup ∧ (m.origins.map Prod.fst).Nodup ∧
  (m.objects.map Prod.fst).Nodup ∧ ReleaseTrace.bounded m ∧
  ∀ i, Balance (m.obj? i) (ended m.trace.toList i) (q i)

abbrev Safe (m : Machine P) := Facts m (total m.strands)

theorem Facts.ids (h : Facts m q) : (m.strands.map Strand.id).Nodup := h.2.1
theorem Facts.originKeys (h : Facts m q) : (m.origins.map Prod.fst).Nodup := h.2.2.1
theorem Facts.objectKeys (h : Facts m q) : (m.objects.map Prod.fst).Nodup := h.2.2.2.1
theorem Facts.bound (h : Facts m q) : ReleaseTrace.bounded m := h.2.2.2.2.1
theorem Facts.balance (h : Facts m q) (i : ObjId) :
    Balance (m.obj? i) (ended m.trace.toList i) (q i) := h.2.2.2.2.2 i

theorem Facts.less (h : Facts m q) {q' : ObjId → Nat} (le : ∀ i, q' i ≤ q i) : Facts m q' := by
  refine ⟨h.1, h.ids, h.originKeys, h.objectKeys, h.bound, fun i => ⟨(h.balance i).1, ?_⟩⟩
  exact Nat.le_trans (Nat.add_le_add_right (le i) _) (h.balance i).2

theorem Facts.store (h : Facts m q) {t : Store} (ht : Clean t) :
    Facts { m with store := t } q :=
  ⟨ht, h.2⟩

theorem Facts.install (h : Facts m q) (st : Strand P)
    (le : ∀ i, total (m.setStrand st).strands i ≤ q i) : Safe (m.setStrand st) := by
  have g := h.less le
  exact ⟨g.1, by rw [OwnStep.setStrand_ids]; exact g.ids, g.2.2⟩

theorem total_set (nd : (m.strands.map Strand.id).Nodup) (st : Strand P) (i : ObjId) :
    total (m.setStrand st).strands i ≤ due st.pending i + total m.strands i := by
  cases hx : m.strand? st.id with
  | some z =>
    have eq := replace_total (st := st) nd hx i
    change total (m.strands.map fun z => if z.id == st.id then st else z) i ≤ _
    omega
  | none =>
    have absent : st.id ∉ m.strands.map Strand.id := by
      intro mem
      obtain ⟨z, hz, he⟩ := List.mem_map.mp mem
      have found := OwnStep.find?_of_nodup nd hz
      rw [he] at found
      unfold Machine.strand? at hx
      rw [hx] at found
      cases found
    change total (m.strands.map fun z => if z.id == st.id then st else z) i ≤ _
    rw [unchanged absent]
    exact Nat.le_add_left _ _

theorem Safe.quietSet (h : Safe m) (st : Strand P) (quiet : NoLifeOwed st.pending) :
    Safe (m.setStrand st) := by
  apply h.install
  intro i
  simpa only [due_zero quiet, Nat.zero_add] using total_set (m := m) h.ids st i

theorem Facts.trace (h : Facts m q) {t : Array Event}
    (eq : ∀ i, ended t.toList i = ended m.trace.toList i) : Facts { m with trace := t } q := by
  refine ⟨h.1, h.ids, h.originKeys, h.objectKeys, h.bound, fun i => ?_⟩
  change Balance _ (ended t.toList i) _
  rw [eq]
  exact h.balance i

theorem Facts.emit (h : Facts m q) (y : StrandId) (ks : List EvKind)
    (quiet : ∀ k ∈ ks, k.endsLife = false) : Facts (m.emit y ks) q := by
  unfold Machine.emit
  split
  · apply h.trace
    intro i
    simp only [ended, Array.toList_append, List.filter_append]
    congr 1
    refine (congrArg (List.append _) ?_).trans (List.append_nil _)
    apply List.filter_eq_nil_iff.mpr
    intro e he
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    have := quiet k hk
    cases k <;> simp [EvKind.endsLife] at this ⊢
  · exact h

theorem Safe.emit (h : Safe m) (y : StrandId) (ks : List EvKind)
    (quiet : ∀ k ∈ ks, k.endsLife = false) : Safe (m.emit y ks) := by
  unfold Safe
  rw [Machine.emit_strands]
  exact Facts.emit h y ks quiet


theorem Safe.write {hs : List ObjId} {p : Place} {v : Held} (h : Safe m)
    (ok : lifecycleWrite m y hs p v = .ok n) : Safe n := by
  simp only [lifecycleWrite] at ok
  split at ok
  · rename_i t _ put
    cases ok
    have g : Safe { m with store := t } := h.store (h.1.put put)
    exact g.emit _ _ (StepWalk.quietRows _)
  · cases ok

theorem Safe.counts (h : Safe m) (z : StrandId) (k : Counts)
    (le : (m.counts z).creations ≤ k.creations) : Safe (m.setCounts z k) := by
  refine ⟨h.1, h.ids, ?_, h.objectKeys, ?_, h.balance⟩
  · apply List.nodup_cons.mpr
    refine ⟨?_, List.Pairwise.sublist (List.Sublist.map _ List.filter_sublist) h.originKeys⟩
    intro mem
    obtain ⟨v, hv, eq⟩ := List.mem_map.mp mem
    have := (List.mem_filter.mp hv).2
    simp [eq] at this
  · intro i v hi
    apply Nat.lt_of_lt_of_le (h.bound i v hi)
    rw [counts_ite]
    split
    · rename_i eq
      rw [eq]
      exact le
    · exact Nat.le_refl _

/-- Updating a record preserves its key. Only its own balance can change. -/
theorem Facts.replace (h : Facts m q) {v : Obj} (hv : m.obj? o = some v)
    (w : Obj) {q' : ObjId → Nat} (same : ∀ i, i ≠ o → q' i = q i)
    (atKey : Balance (some w) (ended m.trace.toList o) (q' o)) :
    Facts (m.setObj o w) q' := by
  refine ⟨h.1, h.ids, h.originKeys, ?_, ReleaseTrace.bounded_set h.bound o w, ?_⟩
  · have eq : (m.setObj o w).objects.map Prod.fst = m.objects.map Prod.fst := by
      simp only [Machine.setObj, List.map_map]
      apply List.map_congr_left
      rintro ⟨i, b⟩ _
      simp only [Function.comp_apply]
      split <;> rfl
    rw [eq]
    exact h.objectKeys
  · intro i
    have eq : (m.setObj o w).obj? i =
        (m.obj? i).map (fun b => if i = o then w else b) := ReleaseTrace.lookup_set _ _ _ _
    rw [eq]
    by_cases e : i = o
    · subst i
      simp only [hv, Option.map_some, ↓reduceIte]
      exact atKey
    · rw [same i e]
      simp [e]
      exact h.balance i

theorem Safe.claim (h : Safe m) {v : Obj} (hv : m.obj? o = some v) :
    Safe (m.setObj o { v with claims := v.claims + 1 }) := by
  have b := h.balance o
  rw [hv] at b
  exact h.replace hv _ (q' := total m.strands) (fun _ _ => rfl) b

theorem Safe.claims (h : Safe m) (xs : List Access) : Safe (m.noteClaims xs) := by
  induction xs generalizing m with
  | nil => exact h
  | cons x xs ih =>
    unfold Machine.noteClaims at ih ⊢
    rw [List.foldl_cons]
    apply ih
    split <;> (try split) <;> try exact h
    rename_i v hv
    exact h.claim hv

theorem Safe.increment (h : Safe m) {v : Obj} (hv : m.obj? o = some v)
    (pos : (v.handles != 0) = true) :
    Safe (m.setObj o { v with handles := v.handles + 1 }) := by
  refine h.replace hv _ (q' := total m.strands) (fun _ _ => rfl) ?_
  have b := h.balance o
  rw [hv] at b
  simp at pos
  simpa [Balance, positive, pos, live, dead] using b

theorem Safe.share (h : Safe m) {hs : List ObjId} {p : Place}
    (ok : Kernel.share m y hs o p = .ok n) : Safe n := by
  unfold Kernel.share at ok
  split at ok
  · rename_i v hv
    split at ok
    · rename_i pos
      exact ((h.increment hv pos).emit y [.share o] (by simp [EvKind.endsLife])).write ok
    · cases ok
  · cases ok

theorem Safe.beginAtomic (h : Safe m) (ok : beginStatement m y o = .ok n) : Safe n := by
  unfold beginStatement at ok
  split at ok
  · rename_i v hv
    split at ok
    · rename_i pos
      cases ok
      exact (h.increment hv pos).emit y [.atomicBegin o] (by simp [EvKind.endsLife])
    · cases ok
  · cases ok

theorem Safe.insert (h : Safe m) {i : ObjId} (lt : i.2 < (m.counts i.1).creations)
    (fresh : ∀ v, (i, v) ∉ m.objects) (k : ObjKind) :
    Safe { m with objects := m.objects ++ [(i, { kind := k, handles := 1 })] } := by
  refine ⟨h.1, h.ids, h.originKeys, ?_, ?_, ?_⟩
  · simp only [List.map_append, List.map_cons, List.map_nil, List.nodup_append]
    refine ⟨h.objectKeys, by simp, ?_⟩
    intro j hj l mem
    rw [List.mem_singleton.mp mem]
    intro zj
    subst j
    obtain ⟨⟨z, v⟩, hz, e⟩ := List.mem_map.mp hj
    change z = i at e
    subst z
    exact fresh v hz
  · intro j v mem
    rcases List.mem_append.mp mem with old | new
    · exact h.bound j v old
    · cases List.mem_singleton.mp new
      exact lt
  · intro j
    let v : Obj := { kind := k, handles := 1 }
    change Balance (((m.objects ++ [(i, v)]).find? (·.1 == j)).map Prod.snd)
      (ended m.trace.toList j) (total m.strands j)
    rw [ReleaseTrace.lookup_new _ _ _ _ fresh]
    split
    · rename_i eq
      subst j
      have absent : m.obj? i = none := by
        unfold Machine.obj?
        cases hf : m.objects.find? (·.1 == i) with
        | none => rfl
        | some pair =>
          obtain ⟨z, w⟩ := pair
          have e : z = i := by simpa using List.find?_some hf
          subst z
          exact (fresh w (List.mem_of_find?_eq_some hf)).elim
      have b := h.balance i
      rw [absent] at b
      simp [Balance, dead, positive, live, v] at b ⊢
      exact b
    · exact h.balance j

theorem emit_counts (m : Machine P) (y z : StrandId) (ks : List EvKind) (c : Counts) :
    (m.emit y ks).setCounts z c = (m.setCounts z c).emit y ks := by
  cases he : m.record <;>
    simp [Machine.emit, Machine.noteBindings, Machine.setCounts, Machine.originOf, Machine.strand?, he]

theorem Safe.create (h : Safe m) {hs : List ObjId} {z : StrandId} {k : ObjKind}
    {w : Owned → List ObjId} {v : Owned} {p : Place}
    (ok : Kernel.create m y hs (z, (m.counts z).creations) k w v p = .ok n) :
    Safe (n.setCounts z { m.counts z with creations := (m.counts z).creations + 1 }) := by
  let i : ObjId := (z, (m.counts z).creations)
  let c := { m.counts z with creations := (m.counts z).creations + 1 }
  let u := m.setCounts z c
  have hu : Safe u := h.counts z c (Nat.le_succ _)
  have lt : i.2 < (u.counts i.1).creations := by
    change (m.counts z).creations < ((m.setCounts z c).counts z).creations
    rw [StepWalk.counts_setCounts]
    exact Nat.lt_succ_self _
  have fresh : ∀ b, (i, b) ∉ m.objects := fun b hb => Nat.lt_irrefl _ (h.bound i b hb)
  let t := m.store.setRoot (k.root i) (some (.owned v))
  let b : Machine P := { m with store := t, objects := m.objects ++ [(i, { kind := k, handles := 1 })],
                                walks := m.walks ++ [(i, w)] }
  let ks := [EvKind.create i, .access { kind := .write, place := ⟨k.root i, []⟩ }]
  have hb : Safe (b.setCounts z c) := (hu.insert lt fresh k).store (h.1.set _ _)
  have g : Safe ((b.emit y ks).setCounts z c) := by
    rw [emit_counts]
    exact hb.emit _ _ (by simp [ks, EvKind.endsLife])
  change lifecycleWrite (b.emit y ks) y hs p (.owned (.handle i)) = .ok n at ok
  simp only [lifecycleWrite] at ok
  split at ok
  · rename_i store _ put
    cases ok
    rw [emit_counts]
    have st : Safe { (b.emit y ks).setCounts z c with store } := g.store (g.1.put put)
    exact st.emit _ _ (StepWalk.quietRows _)
  · cases ok


/-! ## From the last handle to the end of life -/

def add (ps : List Pending) (q : ObjId → Nat) (i : ObjId) := due ps i + q i

theorem add_nil (q : ObjId → Nat) : add [] q = q := by
  funext i
  simp [add, due]

theorem add_append (ps rest : List Pending) (q : ObjId → Nat) :
    add (ps ++ rest) q = add rest (add ps q) := by
  funext i
  simp only [add, due_append]
  omega

theorem Facts.endOne (h : Facts m q) {r : Option Place} (ok : endHandle m y o r = .ok (n, ps)) :
    Facts n (add ps q) := by
  simp only [endHandle] at ok
  split at ok
  · cases ok
  · rename_i v hv
    split at ok
    · cases ok
    · rename_i pos
      have old := h.balance o
      rw [hv] at old
      simp at pos
      let w := { v with handles := v.handles - 1, ended := v.ended + 1 }
      split at ok
      · rename_i zero
        cases ok
        apply Facts.emit _ _ _ (by simp [EvKind.endsLife])
        refine h.replace hv w ?_ ?_
        · intro i ne
          simp [add, due, Ne.symm ne]
        · have z : v.handles - 1 = 0 := by simpa using zero
          simpa [Balance, dead, positive, live, w, pos, z, add, due, Nat.add_comm] using old
      · rename_i nz
        cases ok
        rw [add_nil]
        apply Facts.emit _ _ _ (by simp [EvKind.endsLife])
        refine h.replace hv w (fun _ _ => rfl) ?_
        have z : v.handles - 1 ≠ 0 := by simpa using nz
        simpa [Balance, dead, positive, live, w, pos, z] using old

theorem Facts.endMany (h : Facts m q) {os : List ObjId} (ok : endHandles m y os = .ok (n, ps)) :
    Facts n (add ps q) := by
  induction os generalizing m n ps q with
  | nil => cases ok; rw [add_nil]; exact h
  | cons i os ih =>
    rw [endHandles] at ok
    split at ok
    · cases ok
    · rename_i b p first
      split at ok
      · cases ok
      · rename_i u rest next
        cases ok
        rw [add_append]
        exact ih (h.endOne first) next

theorem Facts.complete (h : Facts m q) {os : List ObjId}
    (ok : completeStatement m y os = .ok (n, ps)) : Facts n (add ps q) := by
  induction os generalizing m n ps q with
  | nil => cases ok; rw [add_nil]; exact h
  | cons i os ih =>
    rw [completeStatement] at ok
    split at ok
    · cases ok
    · rename_i b p first
      split at ok
      · cases ok
      · rename_i u rest next
        cases ok
        rw [add_append]
        exact ih ((h.emit y [.atomicEnd i] (by simp [EvKind.endsLife])).endOne first) next

theorem Facts.close (h : Facts m q) {hs : List ObjId} {p d : Place}
    (ok : Kernel.close m y hs p d = .ok (n, ps)) : Facts n (add ps q) := by
  simp only [Kernel.close] at ok
  split at ok
  · rename_i i t _ _ _ put
    exact ((h.store (h.1.put put)).emit y _ (by simp [EvKind.endsLife])).endOne ok
  · cases ok
  · cases ok

theorem Facts.release (h : Facts m q) {p : Place} {w : Owned → List ObjId}
    (ok : Kernel.release w m y p = .ok (n, ps)) : Facts n (add ps q) := by
  simp only [Kernel.release] at ok
  split at ok
  · rename_i v t _ put
    have g := (h.store (h.1.put put)).emit y [.access { kind := .consume, place := p }]
      (by simp [EvKind.endsLife])
    split at ok
    · cases ok; rw [add_nil]; exact g
    · cases ok; rw [add_nil]; exact g
    · rename_i val _
      split at ok
      · exact g.endMany ok
      · exact (g.emit y [.free val.allocations] (by simp [EvKind.endsLife])).endMany ok
  · cases ok

def remove (o : ObjId) (q : ObjId → Nat) (i : ObjId) := if i = o then q i - 1 else q i

theorem Facts.owed (h : Facts m q) (pos : 0 < q o) :
    ∃ v, m.obj? o = some v ∧ v.handles = 0 ∧ v.live = true := by
  have b := (h.balance o).2
  cases hv : m.obj? o with
  | none => simp [hv, positive, live] at b; omega
  | some v =>
    refine ⟨v, rfl, ?_⟩
    simp only [hv, positive, live] at b
    split at b <;> split at b <;> first | omega | simp_all

theorem Facts.finish (h : Facts m q) (pos : 0 < q o) {v : Obj}
    (hv : m.obj? o = some v) (y : StrandId) (recv : Bool) :
    Facts ((m.setObj o { v with live := false }).emit y [.endOfLife o recv]) (remove o q) := by
  obtain ⟨w, hw, z, alive⟩ := h.owed pos
  rw [hv] at hw
  cases hw
  have b := h.balance o
  simp [hv, Balance, live, dead, positive, alive, z] at b
  let u := m.setObj o { v with live := false }
  have g : Facts u (remove o q) := by
    refine h.replace hv _ (fun i ne => by simp [remove, ne]) ?_
    simp [Balance, live, dead, positive, remove, z]
    omega
  unfold Machine.emit
  split
  · refine ⟨g.1, g.ids, g.originKeys, g.objectKeys, g.bound, fun i => ⟨?_, (g.balance i).2⟩⟩
    have eq := (g.balance i).1
    by_cases e : i = o
    · subst i
      have zero : ended u.trace.toList o = 0 := by
        change ended m.trace.toList o = 0
        omega
      have look : u.obj? o = some { v with live := false } := by
        have eq : u.obj? o = (m.obj? o).map (fun x => if o = o then { v with live := false } else x) :=
          ReleaseTrace.lookup_set _ _ _ _
        rw [eq, hv]
        simp
      change ended (u.trace ++ _).toList o ≤ dead (u.obj? o)
      rw [look]
      unfold ended at zero ⊢
      simp [List.filter_append, dead, zero]
    · change ended (u.trace ++ _).toList i ≤ dead (u.obj? i)
      simpa [ended, List.filter_append, Ne.symm e] using eq
  · exact g

theorem Facts.life (h : Facts m q) (pos : 0 < q o) {r : Option Place}
    (ok : endOfLife m y o r = .ok (n, ps)) : Facts n (remove o q) ∧ NoLifeOwed ps := by
  obtain ⟨v, hv, _, alive⟩ := h.owed pos
  have g := h.finish pos hv y r.isSome
  cases r <;> simp only [endOfLife, hv, alive, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ok
  case none =>
    split at ok
    · cases ok; exact ⟨g, by simp [NoLifeOwed]⟩
    · cases ok
  case some dest =>
    split at ok
    · cases ok
    · split at ok
      · cases ok
      · split at ok
        · cases ok
        · rename_i t put
          cases ok
          refine ⟨?_, by simp [NoLifeOwed]⟩
          exact (g.store ((g.1.set _ none).put put)).emit y _ (by simp [EvKind.endsLife])

/-- A batch of newly queued ends can replace the stepping strand's queue.
A release also keeps the rest of the original queue. -/
theorem Safe.enqueue (h : Safe m) (hx : m.strand? s = some x) (hid : st.id = s)
    (eq : n.strands = m.strands) (g : Facts n (add ps (total m.strands)))
    (le : ∀ i, due st.pending i ≤ due ps i + due x.pending i) : Safe (n.setStrand st) := by
  apply g.install
  intro i
  have found : m.strand? st.id = some x := hid.symm ▸ hx
  have sum := replace_total (st := st) h.ids found i
  change total (n.strands.map fun z => if z.id == st.id then st else z) i ≤ _
  rw [eq]
  unfold add
  have := le i
  omega

theorem Safe.pending (h : Safe m) {p : Pending} {es : List Effect}
    (hx : m.strand? s = some x) (ok : pendingStep m st p = .next n es)
    (hid : st.id = s) (hp : x.pending = p :: st.pending) : Safe n := by
  cases p with
  | release place w =>
    cases hr : Kernel.release w m st.id place with
    | error _ => simp [pendingStep, hr] at ok
    | ok res =>
      obtain ⟨b, more⟩ := res
      simp only [pendingStep, hr] at ok
      cases ok
      refine h.enqueue hx hid (release_strands hr) (h.release hr) ?_
      intro i
      simp [hp, due]
  | endOfLife i recv =>
    cases hr : endOfLife m st.id i recv with
    | error _ => simp [pendingStep, hr] at ok
    | ok res =>
      obtain ⟨b, more⟩ := res
      simp only [pendingStep, hr] at ok
      cases ok
      have pos : 0 < total m.strands i := by
        apply Nat.lt_of_lt_of_le _ (due_le (List.mem_of_find?_eq_some hx) i)
        simp [hp, due]
      obtain ⟨g, quiet⟩ := h.life pos hr
      apply g.install
      intro j
      let z := { st with pending := more ++ st.pending }
      have found : m.strand? z.id = some x := by change m.strand? st.id = _; rw [hid, hx]
      have sum := replace_total (st := z) h.ids found j
      change total (b.strands.map fun t => if t.id == z.id then z else t) j ≤ _
      rw [endOfLife_strands hr]
      have extra : due z.pending j = due st.pending j := by
        simp [z, due_append, due_zero quiet]
      rw [extra, hp] at sum
      by_cases e : j = i
      · subst j
        have head : due (Pending.endOfLife i recv :: st.pending) i = due st.pending i + 1 := by
          simp [due]
        rw [head] at sum
        simp only [remove, ↓reduceIte]
        omega
      · have tail : due (Pending.endOfLife i recv :: st.pending) j = due st.pending j := by
          simp [due, Ne.symm e]
        rw [tail] at sum
        simp only [remove, e, ↓reduceIte]
        omega
  | drop act =>
    simp only [pendingStep] at ok
    split at ok
    · cases ok
    · cases ok
      have g := h.emit st.id _ (StepWalk.quietExit m act)
      let b := m.emit st.id (activationEnd m act)
      have eq : (b.dropActivation act).strands = m.strands :=
        Machine.emit_strands _ _ _
      refine h.enqueue (ps := []) hx hid eq ?_ ?_
      · rw [add_nil, ← Machine.emit_strands m st.id (activationEnd m act)]
        exact g.store (g.1.drop act)
      · intro i
        simp [hp, due]


/-! ## Activation and strand insertion -/

theorem Safe.append (h : Safe m) (z : Strand P) (fresh : ∀ t ∈ m.strands, t.id ≠ z.id)
    (empty : z.pending = []) : Safe { m with strands := m.strands ++ [z] } := by
  have eq : total (m.strands ++ [z]) = total m.strands := by
    funext i
    simp [total, List.sum_append, empty, due]
  unfold Safe
  dsimp only
  rw [eq]
  refine ⟨h.1, ?_, h.2.2⟩
  simp only [List.map_append, List.map_cons, List.map_nil, List.nodup_append]
  refine ⟨h.ids, by simp, ?_⟩
  intro i hi j hz
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hi
  rw [List.mem_singleton.mp hz]
  exact fresh t ht

theorem Safe.bind (h : Safe m) {act : ActId} (fresh : act ∉ m.store.acts)
    (args : List (String × Held)) : Safe { m with store := bindArgs m.store act args } :=
  h.store (h.1.bind fresh args)

theorem Safe.child (h : Safe m) (inv : Inv m) (z : StrandId)
    (args : List (String × Held)) (t : Strand P) (id : t.id = z ++ [(m.counts z).started])
    (empty : t.pending = []) :
    Safe (({ m with store := bindArgs m.store (z ++ [(m.counts z).started], 0) args,
                    strands := m.strands ++ [t] } : Machine P).setCounts z
      { m.counts z with started := (m.counts z).started + 1 }) := by
  have g := h.bind ((Rel.refl (s := z) inv).freshChild z) args
  have f : ∀ u ∈ m.strands, u.id ≠ t.id := by rw [id]; exact OwnStep.fresh_child inv z
  exact (g.append t f empty).counts z _ (Nat.le_refl _)

theorem Safe.member (h : Safe m) (inv : Inv m) (y z : StrandId) (site : Nat) (cells : List Cell)
    (r : StrandReach) (k : Nat) (entry : P) (args : List (String × Held)) :
    Safe (startNext m y z site cells r k entry args) := by
  have g : Safe (startBase m y z site cells r k entry args) := by
    unfold startBase
    dsimp only
    apply Safe.child h inv
    · rfl
    · rfl
  apply Safe.emit g
  intro kind mem
  rcases List.mem_cons.mp mem with rfl | rest
  · rfl
  · exact StepWalk.quietArgs _ _ _ rest

theorem Safe.launch {z : StrandId} (ho : a.originOf s = z) (hx : ∃ x, a.strand? s = some x)
    (y : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (i : Nat),
      FrameStep.Rel s a m → Safe m → Safe (startMembers m y z site cells r i entries).1
  | [], _, _, _, h => h
  | (entry, args) :: rest, m, i, rel, h => by
    rw [startMembers_cons]
    exact Safe.launch ho hx y site cells r rest _ (i + 1) (rel.memberNext ho hx y site cells r i entry args)
      (h.member rel.now y z site cells r i entry args)

theorem Safe.inOrder {z : StrandId} (ho : a.originOf s = z) (hx : ∃ x, a.strand? s = some x)
    (site : Nat) : ∀ (entries : List (P × List (String × Held))) (m : Machine P) (i : Nat),
      FrameStep.Rel s a m → Safe m → Safe (inOrderMembers m z site i entries).1
  | [], _, _, _, h => h
  | (entry, args) :: rest, m, i, rel, h => by
    rw [inOrderMembers_cons]
    have g := h.bind ((Rel.refl (s := s) rel.now).freshChild z) args
    have next : Safe (inOrderNext m z site i args) :=
      g.counts z { m.counts z with started := (m.counts z).started + 1 } (Nat.le_refl _)
    exact Safe.inOrder ho hx site rest _ (i + 1) (rel.inOrderStep ho hx site i args) next

theorem Safe.reduce (h : Safe m) {r : StrandReach} {acts : List ActId} {cl : CellPart}
    (ok : reduceCell m y r acts cl = .ok n) : Safe n := by
  let reads := acts.map fun a => EvKind.access { kind := .read, place := cl.copy a }
  have quiet : ∀ k ∈ reads, k.endsLife = false := by
    intro k mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    rfl
  simp only [reduceCell] at ok
  split at ok
  · split at ok
    · split at ok
      · cases ok
      · apply Safe.write _ ok
        apply Safe.emit h
        intro k mem
        rcases List.mem_cons.mp mem with rfl | ht
        · rfl
        · exact quiet _ ht
    · cases ok
  · split at ok
    · exact (h.emit y reads quiet).write ok
    · cases ok; exact h.emit y reads quiet

theorem Safe.reduceAll (h : Safe m) {r : StrandReach} {acts : List ActId} {i : Nat} {cs : List Cell}
    (ok : reduceCells m y r acts i cs = .ok n) : Safe n :=
  reduceCells_keeps (R := Safe) ok
    (fun ks reads => h.emit y ks fun k mem => by obtain ⟨_, _, _, rfl⟩ := reads k mem; rfl)
    (fun _ _ _ _ g first => g.reduce first)

theorem Safe.results (h : Safe m) {r : StrandReach} {ids : List StrandId}
    (ok : joinResults m y r ids = .ok n) : Safe n := by
  induction ids generalizing m with
  | nil => cases ok; exact h
  | cons i ids ih =>
    rw [joinResults] at ok
    repeat' split at ok
    all_goals first
      | (cases ok; done)
      | exact ih h ok
      | (rename_i _ hw; exact ih (h.write hw) ok)

private theorem total_filter (xs : List (Strand P)) (p : Strand P → Bool) (i : ObjId) :
    total (xs.filter p) i ≤ total xs i := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.filter_cons, total_cons]
    split
    · rw [total_cons]
      exact Nat.add_le_add_left ih _
    · exact Nat.le_trans ih (Nat.le_add_left _ _)

theorem Safe.retire (h : Safe m) {g : GuardAttempt P} (ready : g.canRetire m s = true) :
    Safe (g.retire m) := by
  have less := h.less (fun i => total_filter m.strands (fun x => !g.child x.id) i)
  have keys := (h.counts g.origin (m.counts g.origin) (Nat.le_refl _)).originKeys
  have reset : ((m.setCounts g.origin g.base).origins.map Prod.fst).Nodup := keys
  refine ⟨h.1, List.Pairwise.sublist (List.Sublist.map _ List.filter_sublist) h.ids,
    List.Pairwise.sublist (List.Sublist.map _ List.filter_sublist) reset,
    h.objectKeys, ?_, less.balance⟩
  intro i v mem
  have present : (i, v) ∈ m.objects := mem
  simp only [GuardAttempt.canRetire, Bool.and_eq_true, Bool.not_eq_true'] at ready
  have outside : g.privateObject i = false := by
    cases hit : g.privateObject i with
    | false => rfl
    | true =>
      have bad : m.objects.any (fun e => g.privateObject e.1) = true :=
        List.any_eq_true.mpr ⟨(i, v), present, hit⟩
      rw [ready.1.1.1.1.1] at bad
      contradiction
  simp only [GuardAttempt.privateObject, Bool.or_eq_false_iff] at outside
  rw [StepWalk.counts_retire, outside.1]
  by_cases eq : i.1 = g.origin
  · simpa [eq] using outside.2
  · simpa [eq] using h.bound i v present

theorem Safe.guardReturn (h : Safe m) {g : GuardAttempt P} {order : List StrandId}
    {eff es : List Effect} (hp : st.pending = [])
    (ok : finishGuard order eff m st g = .next n es) : Safe n := by
  unfold finishGuard at ok
  split at ok
  · cases ok
  · rename_i answer reads evaluated
    have clear : Safe { m with store := m.store.setRoot g.result none } :=
      h.store (h.1.set _ _)
    have cut := clear.emit st.id (g.resultEvents reads) (by
      intro k hk
      rcases List.mem_append.mp hk with access | cleanup
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp access
        rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at cleanup
        rcases cleanup with rfl | rfl <;> rfl)
    have quiet : NoLifeOwed st.pending := by simp [NoLifeOwed, hp]
    simp only [settleGuard] at ok
    split at ok
    · cases ok
      exact (cut.emit st.id (g.header.effects g.target) (by
        intro k hk
        obtain ⟨_, _, _, rfl⟩ := Atomic.effects_of hk
        rfl)).quietSet _ quiet
    · split at ok
      · rename_i ready
        cases ok
        exact (cut.retire ready).quietSet _ quiet
      · cases ok

/-! ## The shared walk over all sources -/

def Kept (s : StrandId) (a m : Machine P) : Prop := FrameStep.Rel s a m ∧ Safe m

def Finished (s : StrandId) (a m : Machine P) : Prop := FrameStep.After s a m ∧ Safe m

theorem walk [Code C P] (c : C) (env : Env) (s : StrandId) :
    StepWalk c env s (Kept (P := P) s) (Finished s) := by
  let w := frameWalk c env s
  exact {
    pending := fun h hs ok hid hp hf step mode same =>
      ⟨w.pending h.1 hs ok hid hp hf step mode same, h.2.pending hs ok hid hp⟩
    row := by
      intro a r code t evs ctl y stamp h ok src
      have g : Safe { a with store := t } := h.2.store (h.2.1.row code ok)
      exact ⟨w.row h.1 ok src, (g.emit y _ (StepWalk.quietStamped stamp evs)).claims _⟩
    set := fun h hs hid quiet fr adm adv src take =>
      ⟨w.set h.1 hs hid quiet fr adm adv src take, h.2.quietSet _ quiet⟩
    emit := fun h quiet still =>
      ⟨w.emit h.1 quiet still, h.2.emit _ _ (EvKind.endsLife_of_touches quiet)⟩
    ended := fun h => ⟨w.ended h.1, h.2⟩
    drop := fun h owed left => ⟨w.drop h.1 owed left, h.2.store (h.2.1.drop _)⟩
    write := fun h ok own => ⟨w.write h.1 ok own, h.2.write ok⟩
    counts := fun h ho ha hs hc => ⟨w.counts h.1 ho ha hs hc, h.2.counts _ _ hc⟩
    call := by
      intro a m y z args h ho hx
      have g := h.2.bind ((Rel.refl (s := s) h.1.now).freshCall z) args
      refine ⟨w.call h.1 ho hx, ?_⟩
      apply Safe.counts (g.emit y _ (StepWalk.quietArgs _ _))
      rw [StepWalk.counts_emit]
      exact Nat.le_refl _
    start := by
      intro a m y z entry args dest walk h ho hx source
      refine ⟨w.start h.1 ho hx source, ?_⟩
      apply Safe.emit
      · exact h.2.child h.1.now z args _ rfl rfl
      · intro k hk
        rcases List.mem_cons.mp hk with rfl | rest
        · rfl
        · exact StepWalk.quietArgs _ _ _ rest
    launch := fun h ho hx => ⟨w.launch h.1 ho hx, Safe.launch ho hx _ _ _ _ _ _ _ h.1 h.2⟩
    inOrder := fun h ho hx => ⟨w.inOrder h.1 ho hx, Safe.inOrder ho hx _ _ _ _ h.1 h.2⟩
    create := fun h ho ok src own first => ⟨w.create h.1 ho ok src own first, h.2.create ok⟩
    share := fun h ok own src => ⟨w.share h.1 ok own src, h.2.share ok⟩
    close := by
      intro a m n y hs p d pend x st h ok hsx hid hp fr adv mode same own reach take
      refine ⟨w.close h.1 ok hsx hid hp fr adv mode same own reach take, ?_⟩
      apply (h.2.close ok).install
      intro i
      have le := total_set (m := n) (h.2.close ok).ids st i
      rw [hp, OwnStep.close_strands ok] at le
      exact le
    begin := fun h ok src => ⟨w.begin h.1 ok src, h.2.beginAtomic ok⟩
    complete := by
      intro a m n y os pend x st h ok hsx hid hp fr adv mode same take
      refine ⟨w.complete h.1 ok hsx hid hp fr adv mode same take, ?_⟩
      apply (h.2.complete ok).install
      intro i
      have le := total_set (m := n) (h.2.complete ok).ids st i
      rw [hp, OwnStep.complete_strands _ ok] at le
      exact le
    reduce := fun h ok own => ⟨w.reduce h.1 ok own, h.2.reduceAll ok⟩
    results := fun h ok own => ⟨w.results h.1 ok own, h.2.results ok⟩
    guardReturn := fun h hs hid attempt current stack hp steps mode rel held ctx origins dest ok =>
      ⟨w.guardReturn h.1 hs hid attempt current stack hp steps mode rel held ctx origins dest ok,
       h.2.guardReturn hp ok⟩
    finish := fun h => ⟨.ordinary h.1, h.2⟩
    commit := fun h => ⟨w.commit h.1, h.2⟩
    note := fun h => ⟨w.note h.1, h.2⟩ }

/-- The host marks the source of events but preserves their kinds. -/
theorem Safe.mark (h : Safe m) (pre : a.trace.toList <+: m.trace.toList) :
    Safe (m.markHost a.trace.size) := by
  obtain ⟨events, eq⟩ := pre
  have tr := Machine.markHost_append eq.symm
  apply Facts.trace h
  intro i
  change ended (m.markHost a.trace.size).trace.toList i = _
  rw [tr, ← eq]
  simp [ended, List.filter_append, List.filter_map, Function.comp_def]

theorem host (s : StrandId) : HostWalk s (Kept (P := P) s) where
  mark := fun h => ⟨(frameHost s).mark h.1, h.2.mark h.1.trace⟩
  produced := by
    intro a m x md here h hs eq mode
    refine ⟨(frameHost s).produced here.1 h.1 hs eq mode, ?_⟩
    have curr : m.strand? s = some x := by unfold Machine.strand?; rw [eq]; exact hs
    have hid := StepWalk.found_id hs
    refine h.2.enqueue (ps := []) curr hid rfl ?_ ?_
    · rw [add_nil]; exact h.2
    · intro i; simp [due]
  hostEnded := by
    intro a m v h
    refine ⟨(frameHost s).hostEnded h.1, ?_⟩
    let e : Event := { strand := [], kind := .hostTermination v, origin := [], byHost := true }
    have g := Facts.trace h.2 (t := if m.record then m.trace.push e else m.trace) (by
      intro i
      split <;> simp [ended, List.filter_append, e])
    exact g

theorem started [Code C P] (c : C) : Safe (Machine.start c : Machine P) := by
  refine ⟨⟨Machine.start_roots_nodup c, EntryStart.nodup_acts _⟩, by simp [Machine.start, Machine.startAt],
    ?_, Machine.start_objects_nodup c, fun o b h => ?_, fun i => ?_⟩
  · simp only [Machine.start, Machine.startAt]
    split <;> simp
  · obtain ⟨_, _, _, _, _, lt⟩ := Machine.start_objects_mem h
    exact lt
  · have none : ended (Machine.start c : Machine P).trace.toList i = 0 := by
      unfold ended
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro e he
      have keeps := Machine.start_event_keeps he
      split
      · rename_i o r k
        exact absurd k (keeps o r)
      · simp
    have owed : total (Machine.start c : Machine P).strands i = 0 := by
      simp [Machine.start, Machine.startAt, total, due]
    rw [none, owed]
    cases h : (Machine.start c : Machine P).obj? i with
    | none => simp [Balance, live, dead, positive]
    | some b =>
      obtain ⟨alive, _⟩ := Machine.start_obj?_live h
      refine ⟨Nat.zero_le _, ?_⟩
      show 0 + (if b.handles = 0 then 0 else 1) ≤ (if b.live = true then 1 else 0)
      rw [alive]
      split <;> decide

theorem reached [Code C P] {c : C} {env : Env} (path : Reaches c env (Machine.start c) m) :
    Safe m := by
  refine reaches_invariant Safe (started c) ?_ path
  intro u v src reach h step
  have inv := inv_reaches reach (inv_start c)
  exact ((walk c env src.concerns).source (host src.concerns) ⟨Rel.refl inv, h⟩ step).2

theorem reserved_id {id : StrandId} (r : Lineage.Reserved m id) :
    id = [] ∨ ∃ z i, id = z ++ [i] ∧ i < (m.counts z).started := by
  cases eq : id.reverse with
  | nil => left; simpa using congrArg List.reverse eq
  | cons i rev =>
    have e : id = rev.reverse ++ [i] := by simpa using congrArg List.reverse eq
    exact .inr ⟨_, _, e, r _ _ (by rw [e]; exact List.prefix_refl _)⟩

end Reachability

open Reachability

/-- In addition to the bound in `ReachableWellFormed`, every activation
in the store has an identity distinct from the others. -/
theorem activationIds_nodup {C P : Type} [Code C P] {c : C} {env : Env} {m : Machine P}
    (path : Reaches c env (Machine.start c) m) : m.store.acts.Nodup :=
  (reached path).1.2

theorem creationFresh : CreationFresh := by
  intro C P _ c env m path
  exact (reached path).objectKeys

theorem endOfLifeOnce : EndOfLifeOnce := by
  intro C P _ c env m path o
  apply Nat.le_trans ((reached path).balance o).1
  cases m.obj? o with
  | none => exact Nat.zero_le _
  | some v => simp only [dead]; split <;> decide

/-- A machine whose records keep the invariants of a reached one is well
formed. -/
theorem wellFormed_of {P : Type} {m : Machine P} (h : Safe m) (inv : FrameStep.Inv m)
    (ids : (m.strands.map (·.id)).Nodup) : m.WellFormed := by
  refine ⟨ids, h.1.1, h.originKeys, fun st mem => reserved_id (inv.ids st mem),
    h.bound, fun act mem => (inv.acts act mem).1, ?_⟩
  intro st mem o r owed
  apply h.owed
  apply Nat.lt_of_lt_of_le _ (due_le mem o)
  unfold due
  apply Nat.pos_of_ne_zero
  intro zero
  have none := List.filter_eq_nil_iff.mp (List.length_eq_zero_iff.mp zero)
  exact none _ owed (by simp)

theorem reachableWellFormed : ReachableWellFormed := by
  intro C P _ c env m path
  exact wellFormed_of (reached path) (FrameStep.inv_reaches path (FrameStep.inv_start c)) (strandIds_nodup path)

/-! ## At a machine of a run -/

section
variable {C P Ty : Type} [Code C P] {R : SeqRun C P Ty} {m : Machine P}

theorem SeqRun.At.safe (h : R.At m) : Safe m := by
  refine h.invariant Safe (Reachability.started R.code) fun u v src here old goes => ?_
  refine (StepWalk.goes (walk R.code R.env src.concerns) (Reachability.host src.concerns)
    ⟨FrameStep.Rel.refl here.inv, old⟩ rfl rfl (here.steps goes)
    (fun _ act k => ⟨k.1.drop act, k.2.store (k.2.1.drop act)⟩) fun _ _ _ _ _ turn => ?_).2
  exact ⟨.ordinary (turn.rel here.inv), old.quietSet _ fun _ _ mem => by cases mem⟩

theorem SeqRun.At.wellFormed (h : R.At m) : m.WellFormed := wellFormed_of h.safe h.inv h.strandIds_nodup

theorem SeqRun.At.activationIds_nodup (h : R.At m) : m.store.acts.Nodup := h.safe.1.2

end

/-- Every machine of a run is well formed. -/
theorem SeqRun.machinesWellFormed : SeqRun.MachinesWellFormed := fun _ _ _ _ _ _ h => h.wellFormed

end Kernel
