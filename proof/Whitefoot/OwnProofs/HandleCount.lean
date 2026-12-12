import Whitefoot.OwnProofs.Handles
import Whitefoot.OwnProofs.Joins

/-!
# Part L4, block H, part 3 (#1038) — handles at each machine

`Realized.CountHandles` gives the count in the form `StepsFaithful.counted`
uses. Agreement at a passed machine uses only reachability, so the count
can be used to prove race freedom.
-/

namespace Kernel

/-- A pointwise proof at reached machines supplies the count throughout
the execution. Only reachability changes when taking a prefix. -/
theorem counted_of_reached {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}
    (h : ∀ m, R.Reached m → HandlesCountedIn m) {m : Machine P} (hr : R.Reached m) :
    ∀ m₀, PassesThrough R.code R.env m m₀ → HandlesCountedIn m₀ :=
  fun m₀ hp => h m₀ ⟨hr.1, hr.2.1, hp.1, hr.2.2.2⟩

namespace HandleCount

/-! ## What a creation's walk visits

A slot map need not be injective. First show agreement on membership.
The number of occurrences will follow at the release step from the
successful ends and the bound on outstanding handles. -/

def Visits (os : List ObjId) (v : Owned) : Prop :=
  ∀ o, o ∈ os ↔ o ∈ v.handles

private theorem part_mem {ps : Parts} {i : Nat} {v : Owned} {o : ObjId}
    (h : ps.get? i = some (some v)) (ho : o ∈ v.handles) : o ∈ ps.handles := by
  induction i generalizing ps with
  | zero =>
    cases ps <;> simp [Parts.get?] at h
    subst v
    exact List.mem_append_left _ ho
  | succ i ih =>
    cases ps with
    | nil => simp [Parts.get?] at h
    | vacant r => exact ih (ps := r) h
    | full w r => exact List.mem_append_right _ (ih (ps := r) h)

private theorem mem_part (o : ObjId) : ∀ ps : Parts, o ∈ ps.handles →
    ∃ i v, i < ps.length ∧ ps.get? i = some (some v) ∧ o ∈ v.handles
  | .nil, h => by simp [Parts.handles] at h
  | .vacant r, h => by
    obtain ⟨i, v, hi, hv, ho⟩ := mem_part o r h
    exact ⟨i + 1, v, Nat.succ_lt_succ hi, hv, ho⟩
  | .full w r, h => by
    rcases List.mem_append.mp h with hw | hr
    · exact ⟨0, w, Nat.zero_lt_succ _, rfl, hw⟩
    obtain ⟨i, v, hi, hv, ho⟩ := mem_part o r hr
    exact ⟨i + 1, v, Nat.succ_lt_succ hi, hv, ho⟩

section
variable {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {n : Nat}

private theorem part_fit {ts : List Ty} {ps : Parts} {k i : Nat} {v : Owned}
    (h : partsFitF (fitsF tc n) [] k ts ps = true) (hg : ps.get? i = some (some v)) :
    ∃ t, ts[i]? = some t ∧ fitsF tc n t v [] = true := by
  induction i generalizing ts ps k with
  | zero =>
    cases ps <;> simp [Parts.get?] at hg
    subst v
    cases ts <;> simp [partsFitF, pathsUnder] at h
    exact ⟨_, rfl, h.1⟩
  | succ i ih =>
    cases ts with
    | nil => cases ps <;> simp [partsFitF, Parts.get?] at h hg
    | cons t ts =>
      cases ps with
      | nil => simp [Parts.get?] at hg
      | vacant r => simp [partsFitF, pathsUnder] at h
      | full w r =>
        obtain ⟨u, hu, hf⟩ := ih (ps := r) (ts := ts) (k := k + 1)
          (Bool.and_eq_true_iff.mp h).2 hg
        exact ⟨u, hu, hf⟩

private theorem slot_fit {e : Ty} {ps : Parts} {k i : Nat} {v : Owned}
    (h : slotsFitF (fitsF tc n e) [] k ps = true) (hg : ps.get? i = some (some v)) :
    fitsF tc n e v [] = true := by
  induction i generalizing ps k with
  | zero =>
    cases ps <;> simp [Parts.get?] at hg
    subst v
    simp [slotsFitF, pathsUnder] at h
    exact h.1
  | succ i ih =>
    cases ps with
    | nil => simp [Parts.get?] at hg
    | vacant r => exact ih (ps := r) (k := k + 1) h hg
    | full w r => exact ih (ps := r) (k := k + 1) (Bool.and_eq_true_iff.mp h).2 hg

private theorem walk_fields (ih : ∀ t v, fitsF tc n t v [] = true → Visits (walkF tc n t v) v)
    {ts : List Ty} {ps : Parts} (h : partsFitF (fitsF tc n) [] 0 ts ps = true) (o : ObjId) :
    o ∈ walkParts (walkF tc n) ts ps ↔ o ∈ ps.handles := by
  unfold walkParts
  constructor
  · intro ho
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp ho
    split at hi
    · rename_i v t hv ht
      obtain ⟨u, hu, hf⟩ := part_fit h hv
      rw [ht] at hu
      cases hu
      exact part_mem hv ((ih t v hf o).mp hi)
    · simp at hi
  · intro ho
    obtain ⟨i, v, _, hv, hm⟩ := mem_part o ps ho
    obtain ⟨t, ht, hf⟩ := part_fit h hv
    refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (List.getElem?_eq_some_iff.mp ht).1, ?_⟩
    simp only [hv, ht]
    exact (ih t v hf o).mpr hm

private theorem walk_slots (ih : ∀ t v, fitsF tc n t v [] = true → Visits (walkF tc n t v) v)
    {e : Ty} {ps : Parts} (h : slotsFitF (fitsF tc n e) [] 0 ps = true)
    (is : List Nat) (slot : Nat → Nat)
    (filled : ∀ i v, i < ps.length → ps.get? i = some (some v) → i ∈ is.map slot)
    (o : ObjId) :
    o ∈ is.flatMap (fun i => match ps.get? (slot i) with
      | some (some w) => walkF tc n e w
      | _ => []) ↔ o ∈ ps.handles := by
  constructor
  · intro ho
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp ho
    split at hi
    · rename_i v hv
      exact part_mem hv ((ih e v (slot_fit h hv) o).mp hi)
    · simp at hi
  · intro ho
    obtain ⟨j, v, hj, hv, hm⟩ := mem_part o ps ho
    obtain ⟨i, hi, he⟩ := List.mem_map.mp (filled j v hj hv)
    refine List.mem_flatMap.mpr ⟨i, hi, ?_⟩
    simp only [he, hv]
    exact (ih e v (slot_fit h hv) o).mpr hm

private theorem walk_visits (tc : TypeCells Ty) (n : Nat) :
    ∀ t v, fitsF tc n t v [] = true → Visits (walkF tc n t v) v := by
  induction n with
  | zero => simp [fitsF]
  | succ n ih =>
    intro t v hf o
    cases v with
    | agg heap tag ps =>
      simp only [fitsF, show ([] : List Path).contains [] = false from rfl,
        Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hf
      have shape := hf.2
      simp only [walkF, Owned.handles]
      cases he : tc.elem t with
      | none =>
        rw [he] at shape
        cases hv : tc.variants t with
        | nil =>
          simp only [hv] at shape
          exact walk_fields ih shape o
        | cons a ts =>
          simp only [hv] at shape
          cases ht : (a :: ts)[tag]? with
          | none => simp [ht] at shape
          | some us =>
            simp only [ht] at shape
            simp only [ht, Option.getD_some]
            exact walk_fields ih shape o
      | some e =>
        simp only [he, pathsUnder, List.filterMap_nil, Bool.and_eq_true] at shape
        obtain ⟨hw, hs⟩ := shape
        unfold windowShapedExcept at hw
        split at hw
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
          apply walk_slots ih hs
          intro i v hi hg
          have hm := List.all_eq_true.mp hw.2 i (List.mem_range.mpr (hw.1.1.1 ▸ hi))
          simpa [pathsUnder, hg, List.contains_iff_mem] using hm
        · cases hw
    | _ => simp [walkF, Owned.handles]

theorem release_visits {t : Ty} {v : Owned} (h : fitsTy tc t v = true) :
    Visits (releaseWalk tc t v) v :=
  walk_visits tc _ t v h

end

/-! ## Replacing a place

An equality of sums accounts for both filling an empty slot and consuming
one without truncated subtraction. The only uniqueness requirement here
is on roots, not on the paths written by a row. -/

def heldCount (o : ObjId) (h : Option Held) : Nat :=
  (h.toList.flatMap Held.handleList).count o

private def valueCount (o : ObjId) (v : Option Owned) : Nat :=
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
      exact ih hu
    | full v r =>
      rw [Parts.set?] at h
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
      have he := ih hu
      simp only [Parts.get?, Parts.handles, List.count_append]
      omega

private theorem value_set {v v' : Owned} {w : Option Owned} {path : Path}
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
        Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.count_append]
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
          unfold valueCount at hy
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

/-! ## The strand's remaining releases

A scope exit supplies the walks in order. Ending a handle can insert
further work before the next release. These insertions only remove whole
roots, so every release still able to run finds the same value. -/

def ReleasePlace (p : Place) : Prop :=
  match p.root with
  | .binding .. => True
  | .state _ => p.path = []
  | _ => False

def Ready : Store → List Pending → Prop
  | _, [] => True
  | s, .endOfLife _ r :: rest => r = none ∧ Ready s rest
  | s, .release p w :: rest =>
    ReleasePlace p ∧
    (∀ v, s.get? p = some (.owned v) → Visits (w v) v) ∧
    (∀ h t, s.get? p = some h → s.put p none = some t → Ready t rest)

private def Restriction (t s : Store) : Prop :=
  ∀ r h, t.root? r = some h → s.root? r = some h

private theorem same_root {t s : Store} (ht : Restriction t s)
    {p : Place} {h : Held} (hg : t.get? p = some h) :
    t.root? p.root = s.root? p.root ∧ s.get? p = some h := by
  have he : t.root? p.root = s.root? p.root := by
    cases hr : t.root? p.root with
    | none => cases hp : p.path <;> simp [Store.get?, hr, hp] at hg
    | some a => exact (ht _ _ hr).symm
  exact ⟨he, by simpa only [Store.get?, he] using hg⟩

private theorem ready_restrict {s t : Store} {ps : List Pending} (h : Ready s ps)
    (ht : Restriction t s) : Ready t ps := by
  induction ps generalizing s t with
  | nil => trivial
  | cons a ps ih =>
    cases a with
    | endOfLife o r => exact ⟨h.1, ih h.2 ht⟩
    | release p w =>
      refine ⟨h.1, fun v hg => h.2.1 v (same_root ht hg).2, ?_⟩
      intro a u hg hp
      obtain ⟨he, hx⟩ := same_root ht hg
      obtain ⟨v, rfl, hw⟩ := put_root_value hp
      apply ih (h.2.2 a _ hx (hw s he.symm))
      intro r x hr
      by_cases eq : r = p.root
      · subst r
        rw [Store.root?_setRoot_self] at hr ⊢
        exact hr
      · rw [Store.root?_setRoot_other _ _ eq] at hr ⊢
        exact ht r x hr

theorem ready_clear {s : Store} {ps : List Pending} (h : Ready s ps) (r : Root) :
    Ready (s.setRoot r none) ps := by
  apply ready_restrict h
  intro k x hk
  by_cases he : k = r
  · subst k
    rw [Store.root?_setRoot_self] at hk
    contradiction
  · rwa [Store.root?_setRoot_other _ _ he] at hk

theorem ready_state {s : Store} {ps : List Pending} (h : Ready s ps)
    (o : ObjId) (w : Owned → List ObjId)
    (hw : ∀ v, s.root? (.state o) = some (.owned v) → Visits (w v) v) :
    Ready s (.release ⟨.state o, []⟩ w :: ps) := by
  refine ⟨rfl, hw, ?_⟩
  intro a u _ hp
  rw [Store.put_root] at hp
  cases Option.some.inj hp
  exact ready_clear h _

theorem ready_exit {s : Store} {rel : List (Place × (Owned → List ObjId))}
    (had : rel.all (fun (q, _) => ({ kind := .consume, place := q } : Access).admitted []) = true)
    (hw : ∀ (k : Nat) (q : Place) (w : Owned → List ObjId), rel[k]? = some (q, w) →
      ∀ v, (s.releasedBefore rel k).get? q = some (.owned v) → (w v).Perm v.handles) :
    Ready s (rel.map fun (q, w) => Pending.release q w) := by
  induction rel generalizing s with
  | nil => trivial
  | cons a rel ih =>
    obtain ⟨q, w⟩ := a
    rw [List.all_cons, Bool.and_eq_true] at had
    refine ⟨?_, ?_, ?_⟩
    · have hq : ({ kind := .consume, place := q } : Access).admitted [] = true := had.1
      cases he : q.root <;> simp [ReleasePlace, Access.admitted, he] at hq ⊢
    · intro v hv o
      exact (hw 0 q w rfl v hv).mem_iff
    · intro a t _ hp
      apply ih had.2
      intro k p u hk v hg
      apply hw (k + 1) p u hk v
      simpa [Store.releasedBefore, hp] using hg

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

structure Ends (m m' : Machine P) (os : List ObjId) (ps : List Pending) : Prop where
  balance : ∀ o, m'.outstanding o + os.count o = m.outstanding o
  kinds : SameKinds m m'
  store : m'.store = m.store
  walks : m'.walks = m.walks
  strands : m'.strands = m.strands
  ended : m'.ended = m.ended
  insert : ∀ {s rest}, Ready s rest → Ready s (ps ++ rest)

theorem Ends.empty (m : Machine P) : Ends m m [] [] :=
  ⟨fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl, fun h => h⟩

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

theorem one_end {s : StrandId} {o : ObjId} {p : List Pending}
    (h : endHandle m s o none = .ok (m', p)) : Ends m m' [o] p := by
  simp only [endHandle] at h
  split at h
  · cases h
  · rename_i ob ho
    split at h
    · cases h
    · rename_i hn
      let v := {ob with handles := ob.handles - 1, ended := ob.ended + 1}
      have base : ∀ ps, (∀ {t rest}, Ready t rest → Ready t (ps ++ rest)) →
          Ends m ((m.setObj o v).emit s [.handleEnd o]) [o] ps := by
        intro ps ins
        refine ⟨one_balance ho (by simpa using hn) s, ?_, ?_, ?_, ?_, ?_, ins⟩
        · have hk := kinds_set ho v rfl
          unfold Machine.emit
          split <;> exact hk
        all_goals unfold Machine.emit; split <;> rfl
      split at h
      · cases h
        exact base _ (fun hq => ⟨rfl, hq⟩)
      · cases h
        exact base _ (fun hq => hq)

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
        have a := one_end h1
        have b := ih h2
        refine ⟨?_, fun q => (b.kinds q).trans (a.kinds q), b.store.trans a.store,
          b.walks.trans a.walks, b.strands.trans a.strands, b.ended.trans a.ended, ?_⟩
        · intro q
          rw [← a.balance q, ← b.balance q]
          change m2.outstanding q + ([o] ++ os).count q = _
          rw [List.count_append]
          omega
        · intro t rest hr
          rw [List.append_assoc]
          exact a.insert (b.insert hr)

/-- Only one handle can have been issued for an identity in this fragment.
A successful release therefore visits each handle it ends just once. -/
theorem removed_count {os : List ObjId} {v : Owned} (hv : Visits os v)
    (o : ObjId) (hw : os.count o ≤ 1) (hh : v.handles.count o ≤ 1) :
    os.count o = v.handles.count o := by
  have he : 0 < os.count o ↔ 0 < v.handles.count o := by
    rw [List.count_pos_iff, List.count_pos_iff]
    exact hv o
  omega

/-! ## The object table and its pending work -/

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

/-- Creation installs the state and its walk together. The walk stays
registered even after the state is removed. -/
structure Table (m : Machine P) : Prop where
  shared : ∀ o ob, m.obj? o = some ob → ob.kind = .shared
  state : ∀ o v, m.store.root? (.state o) = some v → (m.obj? o).isSome = true
  registered : ∀ o w, m.walk? o = some w → (m.obj? o).isSome = true
  visits : ∀ o w v, m.walk? o = some w → m.store.root? (.state o) = some (.owned v) → Visits (w v) v

theorem Table.keep (ht : Table m) (hk : SameKinds m m') (hw : m'.walks = m.walks)
    (hs : ∀ o v, m'.store.root? (.state o) = some v → m.store.root? (.state o) = some v) :
    Table m' := by
  have he : ∀ o, (m'.obj? o).isSome = (m.obj? o).isSome := by
    intro o
    simpa using congrArg Option.isSome (hk o)
  have hw' : ∀ o, m'.walk? o = m.walk? o := by simp [Machine.walk?, hw]
  constructor
  · intro o ob ho
    have h := hk o
    rw [ho] at h
    obtain ⟨x, hx, heq⟩ := Option.map_eq_some_iff.mp h.symm
    exact heq.symm.trans (ht.shared o x hx)
  · intro o v hv
    rw [he]
    exact ht.state o v (hs o v hv)
  · intro o w ha
    rw [he]
    rw [hw'] at ha
    exact ht.registered o w ha
  · intro o w v ha hv
    rw [hw'] at ha
    exact ht.visits o w v ha (hs _ _ hv)

/-- Count every identity, even before creation and after end of life. -/
structure Account (m : Machine P) : Prop where
  table : Table m
  active : Active m.store
  bound : ∀ o, m.outstanding o ≤ 1
  balance : ∀ o, m.outstanding o = (storeHandles m.store).count o + heldCount o m.ended

/-- Everything needed to resume the same strand after pending work. -/
structure Resumes (m m' : Machine P) (ps : List Pending) : Prop where
  account : Account m'
  strands : m'.strands = m.strands
  acts : m'.store.acts = m.store.acts
  ready : Ready m'.store ps

private theorem cleared_state {s t : Store} {p : Place} (hq : ReleasePlace p)
    (hp : s.put p none = some t) (o : ObjId) (v : Held) (hv : t.root? (.state o) = some v) :
    s.root? (.state o) = some v := by
  by_cases he : p.root = .state o
  · have he' : p.path = [] := by simpa [ReleasePlace, he] using hq
    rw [Store.put, he', he] at hp
    cases Option.some.inj hp
    rw [Store.root?_setRoot_self] at hv
    contradiction
  · obtain ⟨_, rfl, _⟩ := put_root_value hp
    rwa [Store.root?_setRoot_other _ _ (Ne.symm he)] at hv

private theorem active_clear {s t : Store} {p : Place} {v : Held} (ha : Active s)
    (hg : s.get? p = some v) (hp : s.put p none = some t) :
    Active t ∧ t.acts = s.acts := by
  obtain ⟨w, rfl, _⟩ := put_root_value hp
  refine ⟨ha.set w ?_, by cases w <;> rfl⟩
  intro a x he
  cases hr : s.root? (.binding a x) with
  | some h => exact ha a x h hr
  | none => cases hx : p.path <;> simp [Store.get?, hx, he, hr] at hg

private theorem emitted_ends {m₁ : Machine P} {s : StrandId} {es : List EvKind}
    {os : List ObjId} {ps : List Pending} (h : Ends (m₁.emit s es) m' os ps) :
    Ends m₁ m' os ps := by
  unfold Machine.emit at h
  split at h
  · exact ⟨h.balance, h.kinds, h.store, h.walks, h.strands, h.ended, h.insert⟩
  · exact h

private theorem release_ends {s : StrandId} {p : Place} {w : Owned → List ObjId}
    {ps : List Pending} {t : Store} {v : Held} (hg : m.store.get? p = some v)
    (hp : m.store.put p none = some t)
    (h : release w m s p = .ok (m', ps)) :
    Ends {m with store := t} m' (match v with | .owned x => w x | _ => []) ps := by
  cases v with
  | owned x =>
    simp only [release, hg, hp] at h
    split at h
    · exact emitted_ends (many_ends h)
    · exact emitted_ends (emitted_ends (many_ends h))
  | ref | range =>
    simp only [release, hg, hp] at h
    cases h
    exact emitted_ends (Ends.empty _)

theorem release_account {s : StrandId} {p : Place} {w : Owned → List ObjId} {ps rest : List Pending}
    (ha : Account m) (hu : Unique m.store) (hr : Ready m.store (.release p w :: rest))
    (h : release w m s p = .ok (m', ps)) : Resumes m m' (ps ++ rest) := by
  cases hg : m.store.get? p with
  | none => simp [release, hg] at h
  | some v =>
    cases hp : m.store.put p none with
    | none => simp [release, hg, hp] at h
    | some t =>
      let os := match v with | .owned x => w x | _ => []
      have he : Ends {m with store := t} m' os ps := release_ends hg hp h
      have hs : m'.store = t := he.store
      obtain ⟨hat, ht⟩ := active_clear ha.active hg hp
      refine ⟨⟨?_, hs.symm ▸ hat, ?_, ?_⟩, he.strands, by rw [hs, ht], ?_⟩
      · apply ha.table.keep he.kinds he.walks
        rw [hs]
        exact cleared_state hr.1 hp
      · intro o
        have hc : m'.outstanding o + os.count o = m.outstanding o := he.balance o
        have hb := ha.bound o
        omega
      · intro o
        have hc : m'.outstanding o + os.count o = m.outstanding o := he.balance o
        have hb := ha.bound o
        have hm := ha.balance o
        have hd := put_count hu hp o
        rw [hg] at hd
        have hx : os.count o = heldCount o (some v) := by
          have h1 : os.count o ≤ 1 := by omega
          have h2 : heldCount o (some v) ≤ 1 := by omega
          cases v with
          | owned x => exact removed_count (hr.2.1 x hg) o h1 h2
          | ref | range => rfl
        have hend : m'.ended = m.ended := he.ended
        rw [hs, hend]
        omega
      · rw [hs]
        exact he.insert (hr.2.2 v t hg hp)

theorem life_account {s : StrandId} {o : ObjId} {r : Option Place} {ps rest : List Pending}
    (ha : Account m) (hr : Ready m.store (.endOfLife o r :: rest))
    (h : endOfLife m s o r = .ok (m', ps)) : Resumes m m' (ps ++ rest) := by
  obtain ⟨rfl, hrest⟩ := hr
  simp only [endOfLife] at h
  split at h
  · cases h
  · rename_i ob ho
    split at h
    · cases h
    · let u := (m.setObj o {ob with live := false}).emit s [.endOfLife o false]
      have he : Ends m u [] [] := by
        have hb : ∀ q, (m.setObj o {ob with live := false}).outstanding q = m.outstanding q := by
          intro q
          rw [ReleaseTrace.outstanding_set ho]
          split
          · subst q; simp [Machine.outstanding, ho]
          · rfl
        have hk := kinds_set ho {ob with live := false} rfl
        unfold u Machine.emit
        split <;> exact ⟨hb, hk, rfl, rfl, rfl, rfl, fun hq => hq⟩
      have hu : Account u := by
        refine ⟨ha.table.keep he.kinds he.walks (by rw [he.store]; simp), ?_, ?_, ?_⟩
        · rw [he.store]; exact ha.active
        · intro q
          have eq : u.outstanding q = m.outstanding q := he.balance q
          rw [eq]; exact ha.bound q
        · intro q
          have eq : u.outstanding q = m.outstanding q := he.balance q
          rw [eq, he.store, he.ended]; exact ha.balance q
      have hkind := ha.table.shared o ob ho
      simp only [hkind, ObjKind.root] at h
      split at h
      · rename_i w hw
        cases h
        refine ⟨hu, he.strands, congrArg Store.acts he.store, ?_⟩
        have hq : Ready u.store rest := by rw [he.store]; exact hrest
        exact ready_state hq o w (fun v hv => hu.table.visits o w v hw hv)
      · cases h

end HandleCount

end Kernel
