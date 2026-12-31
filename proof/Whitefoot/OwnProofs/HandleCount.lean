module

public import Whitefoot.OwnProofs.Handles
public import Whitefoot.Sparse
public import Whitefoot.OwnProofs.Joins
public import Whitefoot.OwnProofs.Consequences
public import Whitefoot.OwnProofs.ReleaseWalks

/-!
# Part L4, block H, part 3 (#1038) — the handles a store holds

How a write, a dropped activation, the arguments of a new activation and the
end of a handle change the number of handles a machine's store holds, and
where the end of a handle and a release are defined.
`StrandCount.lean` joins these into the count of a run's machines.
-/

@[expose] public section


namespace Kernel

/-- The host's termination step preserves the live objects' counts for
every termination status, whether or not the machine records events. -/
theorem HandlesCountedIn.terminate {C P : Type} [Code C P] {c : C} {env : Env}
    {m m' : Machine P} (hc : HandlesCountedIn m)
    (hstep : stepAt c env m .terminate = some m') : HandlesCountedIn m' := by
  obtain ⟨_, _, _, _, hobjs, hheld, _⟩ := stepAt_terminate hstep
  intro o ob ho hl
  rw [hheld o]
  exact hc o ob (by simpa only [Machine.obj?, hobjs] using ho) hl

/-- A pointwise proof at reached machines supplies the count throughout
the execution, each machine passed being reached (`SeqRun.ReachedWith.earlier`). -/
theorem counted_of_reached {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty}
    (h : ∀ m, R.Reached m → HandlesCountedIn m) {m : Machine P} (hr : R.Reached m) :
    ∀ m₀, R.PassesThrough m m₀ → HandlesCountedIn m₀ :=
  fun m₀ hp => h m₀ (hr.earlier hp.1 hp.2)

namespace HandleCount

/-- A walk visits each handle a value holds as often as the value holds it. -/
abbrev Visits (os : List ObjId) (v : Owned) : Prop := os.Perm v.handles

/-! ## Replacing a place

An equality of sums accounts for both filling an empty slot and consuming
one without truncated subtraction. The only uniqueness requirement here
is on roots, not on the paths written by a row. -/

def heldCount (o : ObjId) : Option Held → Nat
  | none => 0
  | some h => h.handleList.count o

/-- How often a part of a value holds a handle of `o`. -/
def valueCount (o : ObjId) (v : Option Owned) : Nat :=
  heldCount o (v.map Held.owned)

private theorem part_set {ps qs : Parts} {i : Nat} {w : Option Owned}
    (h : ps.set? i w = some qs) (o : ObjId) :
    (qs.handles.count o) + valueCount o (ps.get? i).join =
      (ps.handles.count o) + valueCount o w := by
  induction i generalizing ps qs with
  | zero =>
    cases ps <;> cases w <;> simp [Parts.set?] at h <;> subst qs <;>
      simp [Parts.handles, Parts.get?, valueCount, heldCount, Held.handleList, List.count_append] <;> omega
  | succ i ih =>
    cases ps with
    | nil => simp [Parts.set?] at h
    | vacant r =>
      rw [Parts.set?] at h
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ih (ps := r) (qs := u) hu
    | full v r =>
      rw [Parts.set?] at h
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
      have he := ih hu
      simp only [Parts.get?, Parts.handles, List.count_append]
      omega

private theorem sparse_count (o : ObjId) (k : EntryDefault) (i : Nat) (x : Option Parts) :
    valueCount o (Sparse.unpack k i x) = Sparse.count o x := by
  cases x with
  | none =>
    show (Sparse.absent k i).handles.count o = 0
    rw [Sparse.absent_handles]
    rfl
  | some ps =>
    by_cases empty : ps = .nil
    · subst empty
      rfl
    rw [Sparse.unpack_present empty]
    show (Sparse.present k ps).handles.count o = ps.handles.count o
    rw [Sparse.present_handles]

private theorem keyed_set {s : Sparse} {i : Nat} {w : Option Owned} {v : Owned}
    (h : s.set? i w = some v) (o : ObjId) :
    v.handles.count o + valueCount o (s.get i) =
      s.handles.count o + valueCount o w := by
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [Sparse.get, ← Sparse.unpack_pack hu, sparse_count, sparse_count]
  exact Sparse.put_count o s i u

/-- A path's write changes the handles of the whole by those of the part. -/
theorem value_set {v v' : Owned} {w : Option Owned} {path : Path}
    (h : v.setAt path w = some v') (o : ObjId) :
    v'.handles.count o + valueCount o (v.at? path) =
      v.handles.count o + valueCount o w := by
  induction path generalizing v v' with
  | nil => cases v <;> simp [Owned.setAt] at h
  | cons i path ih =>
    cases v
    case agg heap tag ps =>
      cases path with
      | nil =>
        rw [Owned.setAt] at h
        obtain ⟨qs, hq, rfl⟩ := Option.map_eq_some_iff.mp h
        have hp := part_set hq o
        rw [Owned.at?]
        cases hg : ps.get? i with
        | none => rw [hg] at hp; exact hp
        | some u => rw [hg] at hp; cases u <;> exact hp
      | cons j rest =>
        rw [Owned.setAt] at h
        cases hg : ps.get? i with
        | none => simp [hg] at h
        | some u =>
          cases u with
          | none => simp [hg] at h
          | some a =>
            cases ha : a.setAt (j :: rest) w with
            | none => simp [hg, ha] at h
            | some b =>
              simp only [hg, ha] at h
              obtain ⟨qs, hq, rfl⟩ := Option.map_eq_some_iff.mp h
              have hp := part_set hq o
              have hc := ih ha
              rw [hg] at hp
              rw [Owned.at?, hg]
              change qs.handles.count o + valueCount o (a.at? (j :: rest)) =
                ps.handles.count o + valueCount o w
              change qs.handles.count o + a.handles.count o =
                ps.handles.count o + b.handles.count o at hp
              omega
    case keyed s =>
      cases path with
      | nil =>
        have he := keyed_set (s := s) (i := i) (w := w) (v := v') h o
        rw [Owned.at?]
        cases hg : s.get i <;> rw [hg] at he <;> exact he
      | cons j rest =>
        cases hg : s.get i with
        | none => simp [Owned.setAt, hg] at h
        | some a =>
          cases ha : a.setAt (j :: rest) w with
          | none => simp [Owned.setAt, hg, ha] at h
          | some b =>
            have hs : s.set? i (some b) = some v' := by simpa [Owned.setAt, hg, ha] using h
            have hp := keyed_set hs o
            have hc := ih ha
            rw [hg] at hp
            rw [Owned.at?, hg]
            change v'.handles.count o + valueCount o (a.at? (j :: rest)) =
              s.handles.count o + valueCount o w
            change v'.handles.count o + a.handles.count o =
              s.handles.count o + b.handles.count o at hp
            omega
    all_goals cases path <;> simp [Owned.setAt] at h

def Unique (s : Store) : Prop := (s.roots.map Prod.fst).Nodup

private theorem removed (r : Root) (o : ObjId) (xs : List (Root × Held))
    (hu : (xs.map Prod.fst).Nodup) :
    ((xs.filter (·.1 != r)).flatMap fun a => a.2.handleList).count o +
      heldCount o ((xs.find? (·.1 == r)).map Prod.snd) =
    (xs.flatMap fun a => a.2.handleList).count o := by
  induction xs with
  | nil => simp [heldCount]
  | cons a xs ih =>
    obtain ⟨k, v⟩ := a
    simp only [List.map_cons, List.nodup_cons] at hu
    by_cases he : k = r
    · subst k
      have hkeep : xs.filter (·.1 != r) = xs := by
        refine List.filter_eq_self.mpr ?_
        intro a ha
        exact own_bne_of_ne (fun hk => hu.1 (List.mem_map.mpr ⟨a, ha, hk⟩))
      simp [List.find?, hkeep, heldCount, List.count_append, Nat.add_comm]
    · have h := ih hu.2
      simp only [List.filter_cons, List.find?, own_bne_of_ne he, beq_eq_false_iff_ne.mpr he,
        ↓reduceIte, List.flatMap_cons, List.count_append]
      omega

theorem set_count {s : Store} (hu : Unique s) (r : Root) (w : Option Held) (o : ObjId) :
    (storeHandles (s.setRoot r w)).count o + heldCount o (s.root? r) =
      (storeHandles s).count o + heldCount o w := by
  have h := removed r o s.roots hu
  cases w with
  | none => simpa [heldCount, Store.setRoot, Store.root?, storeHandles] using h
  | some v =>
    simp only [Store.setRoot, storeHandles, List.flatMap_cons, List.count_append, Store.root?]
    rw [Nat.add_assoc, h, Nat.add_comm]
    rfl

theorem put_count {s s' : Store} {p : Place} {w : Option Held} (hu : Unique s)
    (hp : s.put p w = some s') (o : ObjId) :
    (storeHandles s').count o + heldCount o (s.get? p) =
      (storeHandles s).count o + heldCount o w := by
  obtain ⟨r, path⟩ := p
  cases path with
  | nil =>
    rw [Store.put_root] at hp
    cases Option.some.inj hp
    exact set_count hu r w o
  | cons i path =>
    simp only [Store.put] at hp
    cases hr : s.root? r with
    | none => simp [hr] at hp
    | some a =>
      cases a with
      | ref | range => simp [hr] at hp
      | owned v =>
        have combine : ∀ (u : Option Owned) v', w = u.map Held.owned → v.setAt (i :: path) u = some v' →
            s' = s.setRoot r (some (.owned v')) →
            (storeHandles s').count o + heldCount o (s.get? ⟨r, i :: path⟩) =
              (storeHandles s).count o + heldCount o w := by
          intro u v' hw hv hs
          have hx := set_count hu r (some (.owned v')) o
          rw [hr] at hx
          change (storeHandles (s.setRoot r (some (.owned v')))).count o + v.handles.count o =
            (storeHandles s).count o + v'.handles.count o at hx
          have hy := value_set hv o
          rw [hs, hw, Store.get?, hr]
          change (storeHandles (s.setRoot r (some (.owned v')))).count o +
            valueCount o (v.at? (i :: path)) = (storeHandles s).count o + valueCount o u
          omega
        cases w with
        | none =>
          simp only [hr] at hp
          obtain ⟨v', hv, he⟩ := Option.map_eq_some_iff.mp hp
          exact combine none v' rfl hv he.symm
        | some a =>
          cases a with
          | ref | range => simp [hr] at hp
          | owned u =>
            simp only [hr] at hp
            obtain ⟨v', hv, he⟩ := Option.map_eq_some_iff.mp hp
            exact combine (some u) v' rfl hv he.symm

theorem unique_set {s : Store} (h : Unique s) (r : Root) (w : Option Held) :
    Unique (s.setRoot r w) := by
  have hu : ((s.roots.filter (·.1 != r)).map Prod.fst).Nodup :=
    List.Pairwise.sublist (List.Sublist.map _ List.filter_sublist) h
  cases w with
  | none => exact hu
  | some v =>
    apply List.nodup_cons.mpr
    refine ⟨?_, hu⟩
    intro hm
    obtain ⟨a, ha, hk⟩ := List.mem_map.mp hm
    have hb := (List.mem_filter.mp ha).2
    simp [hk] at hb

/-- The change a successful write makes depends on just the root it reaches. -/
theorem put_root_value {s s' : Store} {p : Place} {w : Option Held} (hp : s.put p w = some s') :
    ∃ v, s' = s.setRoot p.root v ∧
      ∀ t : Store, t.root? p.root = s.root? p.root → t.put p w = some (t.setRoot p.root v) := by
  obtain ⟨r, path⟩ := p
  cases path with
  | nil =>
    rw [Store.put_root] at hp
    exact ⟨w, (Option.some.inj hp).symm, fun _ _ => rfl⟩
  | cons i path =>
    simp only [Store.put] at hp
    split at hp
    · obtain ⟨v, hv, he⟩ := Option.map_eq_some_iff.mp hp
      refine ⟨some (.owned v), he.symm, ?_⟩
      intro t ht
      simp_all only [Store.put, Option.map_some]
    · obtain ⟨v, hv, he⟩ := Option.map_eq_some_iff.mp hp
      refine ⟨some (.owned v), he.symm, ?_⟩
      intro t ht
      simp_all only [Store.put, Option.map_some]
    · contradiction

/-! ## Ending the handles in a walk -/

variable {P : Type} {m m' : Machine P}

/-- Object updates that leave the domain and kind of each object intact. -/
def SameKinds (m m' : Machine P) : Prop :=
  ∀ o, (m'.obj? o).map Obj.kind = (m.obj? o).map Obj.kind

theorem kinds_set {o : ObjId} {ob : Obj} (ho : m.obj? o = some ob)
    (v : Obj) (hk : v.kind = ob.kind) : SameKinds m (m.setObj o v) := by
  intro q
  have he : (m.setObj o v).obj? q = (m.obj? q).map (fun x => if q = o then v else x) :=
    ReleaseTrace.lookup_set m.objects o q v
  rw [he]
  by_cases h : q = o
  · simp [h, ho, hk]
  · cases m.obj? q <;> simp [h]

/-- Whether the life of a recorded object goes on. -/
def life (m : Machine P) (o : ObjId) : Option Bool := (m.obj? o).map Obj.live

theorem life_set {o : ObjId} {ob : Obj} (ho : m.obj? o = some ob) (v : Obj) (q : ObjId) :
    life (m.setObj o v) q = if q = o then some v.live else life m q := by
  have he : (m.setObj o v).obj? q = (m.obj? q).map (fun x => if q = o then v else x) :=
    ReleaseTrace.lookup_set m.objects o q v
  unfold life
  rw [he]
  by_cases h : q = o
  · simp [h, ho]
  · cases m.obj? q <;> simp [h]

theorem life_emit (m : Machine P) (y : StrandId) (ks : List EvKind) (q : ObjId) :
    life (m.emit y ks) q = life m q := by
  unfold Machine.emit
  split <;> rfl

theorem life_keep {o : ObjId} {ob : Obj} (ho : m.obj? o = some ob) (v : Obj) (same : v.live = ob.live) (q : ObjId) :
    life (m.setObj o v) q = life m q := by
  rw [life_set ho]
  split
  · rename_i eq
    rw [eq, same]
    simp [life, ho]
  · rfl

/-- A machine after the handles `os` have ended, `ps` the ends of life owed
for the objects whose last handle was among them; that of a shared one names
the receiver `r`, which the end of a close gives. -/
structure Ends (m m' : Machine P) (os : List ObjId) (ps : List Pending) (r : Option Place := none) : Prop where
  balance : ∀ o, m'.outstanding o + os.count o = m.outstanding o
  kinds : SameKinds m m'
  lives : ∀ o, life m' o = life m o
  store : m'.store = m.store
  walks : m'.walks = m.walks
  strands : m'.strands = m.strands
  ended : m'.ended = m.ended
  source : m'.endedByHost = m.endedByHost
  due : ∀ o, m'.outstanding o = 0 → m.outstanding o ≠ 0 → ∃ r, Pending.endOfLife o r ∈ ps
  only : ∀ p ∈ ps, ∃ o ∈ os, p = Pending.endOfLife o none ∨
    p = Pending.endOfLife o r ∧ ∃ ob, m'.obj? o = some ob ∧ ob.kind = .shared
  done : ∀ o r, Pending.endOfLife o r ∈ ps → (m'.obj? o).isSome = true ∧ m'.outstanding o = 0

theorem Ends.empty (m : Machine P) : Ends m m [] [] :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, fun _ h ne => absurd h ne, fun _ h => (nomatch h),
    fun _ _ h => (nomatch h)⟩

/-- What the ends of handles no close receives owe names no receiver. -/
theorem Ends.unreceived {os : List ObjId} {ps : List Pending} (h : Ends m m' os ps) :
    ∀ p ∈ ps, ∃ o, p = Pending.endOfLife o none := fun p hp =>
  (h.only p hp).imp fun _ is => is.2.elim id And.left

/-- What the ends of handles owe are ends of life. -/
theorem Ends.lifes {os : List ObjId} {ps : List Pending} {r : Option Place} (h : Ends m m' os ps r) :
    ∀ p ∈ ps, ∃ o r, p = Pending.endOfLife o r := fun p hp =>
  (h.only p hp).imp fun _ is => is.2.elim (fun eq => ⟨_, eq⟩) fun is => ⟨_, is.1⟩

private theorem one_balance {o : ObjId} {ob : Obj} (ho : m.obj? o = some ob)
    (hn : ob.handles ≠ 0) (s : StrandId) (q : ObjId) :
    ((m.setObj o {ob with handles := ob.handles - 1, ended := ob.ended + 1}).emit s
      [.handleEnd o]).outstanding q + [o].count q = m.outstanding q := by
  let v := {ob with handles := ob.handles - 1, ended := ob.ended + 1}
  have he : ((m.setObj o v).emit s [.handleEnd o]).outstanding q = (m.setObj o v).outstanding q := by
    unfold Machine.emit
    split <;> rfl
  rw [he, ReleaseTrace.outstanding_set ho]
  by_cases h : q = o
  · subst q
    simp [Machine.outstanding, ho, v]
    omega
  · simp [h, Ne.symm h]

theorem one_end {s : StrandId} {o : ObjId} {p : List Pending} {r : Option Place}
    (h : endHandle m s o r = .ok (m', p)) : Ends m m' [o] p r := by
  simp only [endHandle] at h
  split at h
  · cases h
  · rename_i ob ho
    split at h
    · cases h
    · rename_i hn
      let v := {ob with handles := ob.handles - 1, ended := ob.ended + 1}
      have some_ : ob.handles ≠ 0 := by simpa using hn
      have left : ((m.setObj o v).emit s [.handleEnd o]).outstanding o = ob.handles - 1 := by
        have sum := one_balance ho some_ s o
        have was : m.outstanding o = ob.handles := by simp [Machine.outstanding, ho]
        have one : [o].count o = 1 := by simp
        rw [was, one] at sum
        exact Nat.eq_sub_of_add_eq sum
      have base : ∀ ps, (ob.handles - 1 = 0 → ∃ r, Pending.endOfLife o r ∈ ps) →
          (∀ p ∈ ps, p = .endOfLife o (if ob.kind == .shared then r else none)) →
          (∀ q r, Pending.endOfLife q r ∈ ps → q = o ∧ ob.handles - 1 = 0) →
          Ends m ((m.setObj o v).emit s [.handleEnd o]) [o] ps r := by
        intro ps due only done
        have kinds : SameKinds m ((m.setObj o v).emit s [.handleEnd o]) := by
          have hk := kinds_set ho v rfl
          unfold Machine.emit
          split <;> exact hk
        refine ⟨one_balance ho some_ s, kinds, fun q => (life_emit _ _ _ q).trans (life_keep ho v rfl q), ?_, ?_, ?_, ?_, ?_, fun q zero ne => ?_, fun p hp => ⟨o, List.mem_singleton_self o, ?_⟩, fun q r hp => ?_⟩
        · unfold Machine.emit; split <;> rfl
        · unfold Machine.emit; split <;> rfl
        · unfold Machine.emit; split <;> rfl
        · unfold Machine.emit; split <;> rfl
        · unfold Machine.emit; split <;> rfl
        · by_cases eq : q = o
          · subst q
            exact due (left.symm.trans zero)
          · have sum := one_balance ho some_ s q
            have none_ : [o].count q = 0 := by simp [Ne.symm eq]
            rw [none_] at sum
            exact absurd (sum.symm.trans zero) ne
        · have eq := only p hp
          by_cases shared : ob.kind = .shared
          · rw [show (if ob.kind == .shared then r else none) = r by simp [shared]] at eq
            have same := kinds o
            rw [ho] at same
            obtain ⟨ob', here, kind⟩ := Option.map_eq_some_iff.mp same
            exact .inr ⟨eq, ob', here, kind.trans shared⟩
          · rw [show (if ob.kind == .shared then r else none) = none by simp [shared]] at eq
            exact .inl eq
        · obtain ⟨rfl, zero⟩ := done q r hp
          have here := congrArg Option.isSome (kinds q)
          rw [Option.isSome_map, Option.isSome_map, ho] at here
          exact ⟨here, left.trans zero⟩
      split at h
      · rename_i zero
        cases h
        exact base _ (fun _ => ⟨_, List.mem_cons_self⟩) (fun p hp => List.mem_singleton.mp hp)
          (fun q r hp => ⟨(Pending.endOfLife.inj (List.mem_singleton.mp hp)).1, by simpa using zero⟩)
      · rename_i more
        cases h
        exact base _ (fun zero => absurd zero (by simpa using more)) (fun p hp => by cases hp)
          (fun q r hp => by cases hp)

/-- What ends the handles `os` and then the handles `os'` ends them all. -/
theorem Ends.trans {m₁ : Machine P} {os os' : List ObjId} {ps qs : List Pending} (a : Ends m m₁ os ps)
    (b : Ends m₁ m' os' qs) : Ends m m' (os ++ os') (ps ++ qs) := by
  refine ⟨?_, fun q => (b.kinds q).trans (a.kinds q),
    fun q => (b.lives q).trans (a.lives q), b.store.trans a.store,
    b.walks.trans a.walks, b.strands.trans a.strands, b.ended.trans a.ended,
    b.source.trans a.source, ?_, ?_, ?_⟩
  · intro q
    rw [← a.balance q, ← b.balance q, List.count_append]
    omega
  · intro q zero ne
    by_cases mid : m₁.outstanding q = 0
    · exact (a.due q mid ne).imp fun _ => List.mem_append_left _
    · exact (b.due q zero mid).imp fun _ => List.mem_append_right _
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨q, mem, is⟩ := a.only x hx
      exact ⟨q, List.mem_append_left _ mem, .inl (is.elim id And.left)⟩
    · obtain ⟨q, mem, is⟩ := b.only x hx
      exact ⟨q, List.mem_append_right _ mem, .inl (is.elim id And.left)⟩
  · intro q r hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨here, zero⟩ := a.done q r hq
      have same := congrArg Option.isSome (b.kinds q)
      rw [Option.isSome_map, Option.isSome_map] at same
      have sum := b.balance q
      rw [zero] at sum
      exact ⟨same.trans here, Nat.eq_zero_of_add_eq_zero_right sum⟩
    · exact b.done q r hq

/-- What a strand records ends no handle. -/
theorem Ends.emit (m : Machine P) (y : StrandId) (ks : List EvKind) : Ends m (m.emit y ks) [] [] := by
  unfold Machine.emit
  split
  all_goals exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, fun _ h ne => absurd h ne,
    fun _ h => (nomatch h), fun _ _ h => (nomatch h)⟩

theorem many_ends {s : StrandId} {os : List ObjId} {p : List Pending}
    (h : endHandles m s os = .ok (m', p)) : Ends m m' os p := by
  induction os generalizing m m' p with
  | nil => cases h; exact Ends.empty _
  | cons o os ih =>
    cases h1 : endHandle m s o none with
    | error _ => simp [endHandles, h1] at h
    | ok r =>
      obtain ⟨m1, p1⟩ := r
      cases h2 : endHandles m1 s os with
      | error _ => simp [endHandles, h1, h2] at h
      | ok r =>
        obtain ⟨m2, p2⟩ := r
        simp only [endHandles, h1, h2] at h
        cases h
        exact (one_end h1).trans (ih h2)

/-- The completion of an atomic statement ends a handle of each object it
holds. -/
theorem complete_ends {s : StrandId} {os : List ObjId} {ps : List Pending}
    (h : completeStatement m s os = .ok (m', ps)) : Ends m m' os ps := by
  induction os generalizing m m' ps with
  | nil => cases h; exact Ends.empty _
  | cons o os ih =>
    simp only [completeStatement] at h
    split at h
    · cases h
    · rename_i first
      split at h
      · cases h
      · rename_i rest
        cases h
        exact ((Ends.emit m s [.atomicEnd o]).trans (one_end first)).trans (ih rest)

theorem outstanding_emit (m : Machine P) (y : StrandId) (ks : List EvKind) (o : ObjId) :
    (m.emit y ks).outstanding o = m.outstanding o := by
  unfold Machine.emit
  split <;> rfl

/-! ## Ends that are defined -/

/-- An object with a handle that has not ended is one the machine made. -/
theorem counted_object {o : ObjId} (h : m.outstanding o ≠ 0) :
    ∃ ob, m.obj? o = some ob ∧ ob.handles ≠ 0 := by
  unfold Machine.outstanding at h
  cases ho : m.obj? o with
  | none =>
    rw [ho] at h
    exact (h rfl).elim
  | some ob =>
    rw [ho] at h
    exact ⟨ob, rfl, h⟩

/-- A handle ends where its object has one. -/
theorem endHandleOk (s : StrandId) {o : ObjId} (h : m.outstanding o ≠ 0) (r : Option Place := none) :
    ∃ n pend, endHandle m s o r = .ok (n, pend) := by
  obtain ⟨ob, ho, pos⟩ := counted_object h
  have more : (ob.handles == 0) = false := beq_eq_false_iff_ne.mpr pos
  simp only [endHandle, ho, more, Bool.false_eq_true, ↓reduceIte]
  split <;> exact ⟨_, _, rfl⟩

/-- A statement completes where each object it holds has a handle that has not
ended. -/
theorem completeStatementOk {s : StrandId} {os : List ObjId} (once : os.Nodup) (h : ∀ o ∈ os, m.outstanding o ≠ 0) :
    ∃ r, completeStatement m s os = .ok r := by
  induction os generalizing m with
  | nil => exact ⟨_, rfl⟩
  | cons o os ih =>
    obtain ⟨here, once⟩ := List.nodup_cons.mp once
    obtain ⟨n, p, first⟩ := endHandleOk (m := m.emit s [.atomicEnd o]) s (o := o)
      (by rw [outstanding_emit]; exact h o List.mem_cons_self)
    obtain ⟨⟨n', q⟩, rest⟩ := ih (m := n) once fun q hq => by
      have sum := (one_end first).balance q
      have ne : o ≠ q := fun eq => here (eq ▸ hq)
      have zero : [o].count q = 0 := by simp [ne]
      rw [zero, outstanding_emit, Nat.add_zero] at sum
      rw [sum]
      exact h q (List.mem_cons_of_mem _ hq)
    exact ⟨(n', p ++ q), by simp only [completeStatement, first, rest]⟩

/-- A statement begins where each object it names has a handle that has not
ended. -/
theorem beginStatementsOk {s : StrandId} {os : List ObjId} (h : ∀ o ∈ os, m.outstanding o ≠ 0) :
    ∃ n, beginStatements m s os = .ok n := by
  induction os generalizing m with
  | nil => exact ⟨_, rfl⟩
  | cons o os ih =>
    obtain ⟨ob, found, pos⟩ := counted_object (h o List.mem_cons_self)
    have more : (ob.handles != 0) = true := bne_iff_ne.mpr pos
    simp only [beginStatements, beginStatement, found, more, ↓reduceIte]
    refine ih fun q hq => ?_
    rw [outstanding_emit, ReleaseTrace.outstanding_set found]
    split
    · exact Nat.succ_ne_zero _
    · exact h q (List.mem_cons_of_mem _ hq)

/-- A list without repetition holds each member once. -/
theorem nodup_count {l : List ObjId} (once : l.Nodup) (q : ObjId) :
    l.count q = if l.contains q then 1 else 0 := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    obtain ⟨new, once⟩ := List.nodup_cons.mp once
    have rest := ih once
    by_cases same : o = q
    · subst same
      have none_ : l.count o = 0 := List.count_eq_zero.mpr new
      simp [none_]
    · have other : ¬ q = o := fun eq => same eq.symm
      rw [List.count_cons_of_ne same, rest]
      simp [other]

/-- Handles end one by one where each object counts as many as the list
names. -/
theorem endHandlesOk (s : StrandId) :
    ∀ (os : List ObjId) (m : Machine P), (∀ o, os.count o ≤ m.outstanding o) →
      ∃ n pend, endHandles m s os = .ok (n, pend)
  | [], m, _ => ⟨m, [], rfl⟩
  | o :: os, m, bound => by
    have here := bound o
    rw [List.count_cons_self] at here
    obtain ⟨m₁, p₁, first⟩ := endHandleOk (m := m) (o := o) s (by omega)
    have balance := (one_end first).balance
    obtain ⟨n, p₂, rest⟩ := endHandlesOk s os m₁ fun x => by
      have b := bound x
      have e := balance x
      rw [show o :: os = [o] ++ os from rfl, List.count_append] at b
      omega
    exact ⟨n, p₁ ++ p₂, by simp only [endHandles, first, rest]⟩

/-- A walk that visits the handles of the value at a place names no object more
often than the store does. -/
theorem walk_count {s t : Store} {p : Place} {walk : Owned → List ObjId} {v : Owned} (unique : Unique s)
    (get : s.get? p = some (.owned v)) (put : s.put p none = some t) (visits : Visits (walk v) v) (o : ObjId) :
    (walk v).count o ≤ (storeHandles s).count o := by
  rw [visits.count_eq]
  have c := put_count unique put o
  rw [get] at c
  change (storeHandles t).count o + v.handles.count o = (storeHandles s).count o + 0 at c
  omega

/-- A release whose place holds a value and can be cleared is defined where
its walk's handles are counted. -/
theorem releaseRuns {st : Strand P} {p : Place} {walk : Owned → List ObjId} {held : Held}
    {store : Store} (get : m.store.get? p = some held) (put : m.store.put p none = some store)
    (count : ∀ v, held = .owned v → ∀ o, (walk v).count o ≤ m.outstanding o) :
    ∃ n e, pendingStep m st (.release p walk) = .next n e := by
  obtain ⟨m', pend, rel⟩ : ∃ m' pend, release walk m st.id p = .ok (m', pend) := by
    simp only [release, get, put]
    cases held with
    | ref r => exact ⟨_, _, rfl⟩
    | range r q => exact ⟨_, _, rfl⟩
    | owned v =>
      refine endHandlesOk st.id _ _ fun o => Nat.le_trans (count v rfl o) (Nat.le_of_eq ?_)
      split <;> simp only [outstanding_emit] <;> rfl
  simp only [pendingStep, rel]
  exact ⟨_, _, rfl⟩

/-! ## The activations a store holds bindings of -/

/-- Every binding with storage belongs to an activation that still exists. -/
def Active (s : Store) : Prop :=
  ∀ a x h, s.root? (.binding a x) = some h → a ∈ s.acts

theorem Active.set {s : Store} (h : Active s) {r : Root} (w : Option Held)
    (ha : ∀ a x, r = .binding a x → a ∈ s.acts) : Active (s.setRoot r w) := by
  intro a x v hv
  have he : (s.setRoot r w).acts = s.acts := by cases w <;> rfl
  rw [he]
  by_cases hr : Root.binding a x = r
  · exact ha a x hr.symm
  · rw [Store.root?_setRoot_other _ _ hr] at hv
    exact h a x v hv

/-! ## Installing arguments and removing an activation -/

structure Installed (s t : Store) (os : List ObjId) : Prop where
  active : Active t
  state : ∀ o, t.root? (.state o) = s.root? (.state o)
  count : ∀ o, (storeHandles t).count o = (storeHandles s).count o + os.count o

def bind (act : ActId) (s : Store) (args : List (String × Held)) : Store :=
  args.foldl (fun t (n, v) => t.setRoot (.binding act n) (some v)) s

private theorem bind_fresh {s : Store} {act : ActId} {args : List (String × Held)}
    (ha : Active s) (hu : Unique s) (he : act ∈ s.acts)
    (hn : (args.map Prod.fst).Nodup)
    (hf : ∀ n ∈ args.map Prod.fst, s.root? (.binding act n) = none) :
    let t := bind act s args
    Installed s t (args.flatMap fun a => a.2.handleList) ∧ t.acts = s.acts := by
  induction args generalizing s with
  | nil => exact ⟨⟨ha, fun _ => rfl, fun _ => rfl⟩, rfl⟩
  | cons a args ih =>
    obtain ⟨n, v⟩ := a
    simp only [List.map_cons, List.nodup_cons] at hn
    let t := s.setRoot (.binding act n) (some v)
    have hat : Active t := ha.set _ (by intro a x h; cases h; exact he)
    have ht : ∀ x ∈ args.map Prod.fst, t.root? (.binding act x) = none := by
      intro x hx
      have hne : Root.binding act x ≠ .binding act n := by
        intro h; cases h; exact hn.1 hx
      unfold t
      rw [Store.root?_setRoot_other _ _ hne]
      exact hf x (List.mem_cons_of_mem _ hx)
    obtain ⟨hi, hacts⟩ := ih hat (unique_set hu _ _) he hn.2 ht
    refine ⟨⟨hi.active, ?_, ?_⟩, hacts⟩
    · intro o
      exact (hi.state o).trans (Store.root?_setRoot_other _ _ (by intro eq; cases eq))
    · intro o
      have hc := set_count hu (.binding act n) (some v) o
      rw [hf n (by simp), heldCount, heldCount] at hc
      change (storeHandles (bind act t args)).count o =
        (storeHandles s).count o + (v.handleList ++ args.flatMap (fun a => a.2.handleList)).count o
      rw [hi.count, List.count_append]
      unfold t
      omega

theorem bind_args {s : Store} {act : ActId} {args : List (String × Held)}
    (ha : Active s) (hu : Unique s) (hf : act ∉ s.acts) (hn : (args.map Prod.fst).Nodup) :
    Installed s (bindArgs s act args) (args.flatMap fun a => a.2.handleList) ∧
      (bindArgs s act args).acts = act :: s.acts := by
  have ha' : Active (s.beginActivation act) :=
    fun a x h hx => List.mem_cons_of_mem _ (ha a x h hx)
  have hf' : ∀ n ∈ args.map Prod.fst, (s.beginActivation act).root? (.binding act n) = none := by
    intro n _
    rw [Store.root?_beginActivation]
    cases hx : s.root? (.binding act n) with
    | none => rfl
    | some h => exact (hf (ha act n h hx)).elim
  obtain ⟨hi, he⟩ := bind_fresh ha' hu (by simp [Store.beginActivation]) hn hf'
  exact ⟨⟨hi.active, hi.state, hi.count⟩, he⟩

def keep (act : ActId) (r : Root) : Bool :=
  match r with
  | .binding a _ => a != act
  | _ => true

private theorem dropped_root (s : Store) (act : ActId) (r : Root) :
    (s.dropActivation act).root? r = if keep act r then s.root? r else none := by
  change ((s.roots.filter fun x => keep act x.1).find? (·.1 == r)).map Prod.snd = _
  split
  · rename_i hk
    rw [own_find?_filter_of_keeps _ _ (fun x hx => by rw [beq_iff_eq.mp hx]; exact hk)]
    rfl
  · rename_i hk
    rw [own_find?_filter_of_drops _ _ (fun x hx => by rw [beq_iff_eq.mp hx]; simpa using hk)]
    rfl

theorem bind_unique {s : Store} (hu : Unique s) (act : ActId) (args : List (String × Held)) :
    Unique (bindArgs s act args) := by
  have base : Unique (s.beginActivation act) := hu
  unfold bindArgs
  generalize s.beginActivation act = t at base ⊢
  induction args generalizing t with
  | nil => exact base
  | cons p rest ih => exact ih _ (unique_set base (.binding act p.1) (some p.2))

theorem drop_unique {s : Store} (hu : Unique s) (a : ActId) : Unique (s.dropActivation a) := by
  change ((s.roots.filter fun x => keep a x.1).map Prod.fst).Nodup
  exact List.Pairwise.sublist (List.Sublist.map _ List.filter_sublist) hu

theorem drop_active {s : Store} (ha : Active s) (a : ActId) : Active (s.dropActivation a) := by
  intro b x h hh
  rw [dropped_root] at hh
  split at hh
  · rename_i hk
    exact List.mem_filter.mpr ⟨ha _ _ _ hh, hk⟩
  · cases hh

theorem no_handles {v : Owned} (h : v.releaseWork = false) : v.handles = [] := by
  simp [Owned.releaseWork] at h
  exact h.1

theorem no_held_handles {h : Held} (hn : h.releaseWork = false) : h.handleList = [] := by
  cases h with
  | owned v => exact no_handles hn
  | ref | range => rfl

private theorem filter_handles (a : ActId) (xs : List (Root × Held))
    (h : ∀ x ∈ xs, keep a x.1 = false → x.2.handleList = []) :
    ((xs.filter fun x => keep a x.1).flatMap fun x => x.2.handleList) =
      xs.flatMap fun x => x.2.handleList := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    cases hx : keep a x.1 with
    | true => simp only [List.filter_cons, hx, ↓reduceIte, List.flatMap_cons, ht]
    | false => simp [hx, ht, h x (by simp) hx]

theorem drop_handles {s : Store} {a : ActId} (h : (s.held a []).any Held.releaseWork = false) :
    storeHandles (s.dropActivation a) = storeHandles s := by
  apply filter_handles a s.roots
  rintro ⟨r, v⟩ hv hk
  apply no_held_handles
  have hm : v ∈ s.held a [] := by
    refine List.mem_filterMap.mpr ⟨(r, v), hv, ?_⟩
    cases r <;> simp [keep] at hk
    simp [hk]
  cases hx : v.releaseWork with
  | false => rfl
  | true =>
    have ha : (s.held a []).any Held.releaseWork = true := List.any_eq_true.mpr ⟨v, hm, hx⟩
    rw [h] at ha
    contradiction

end HandleCount
end Kernel
