import Whitefoot.OwnProofs.Handles
import Whitefoot.Sparse
import Whitefoot.OwnProofs.Joins
import Whitefoot.OwnProofs.Consequences

/-!
# Part L4, block H, part 3 (#1038) — handles at each machine

`Realized.CountHandles` gives the count in the form `StepsFaithful.counted`
uses. Agreement at a passed machine uses only reachability, so the count
can be used to prove race freedom.
-/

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
variable {Ty : Type} {tc : TypeCells Ty} {n : Nat}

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

/-- Words hold no handle. -/
private theorem words_handles : ∀ ps : Parts, ps.wordsOnly = true → ps.handles = []
  | .nil, _ => rfl
  | .full (.int ..) rest, h => by
    simp only [Parts.wordsOnly] at h
    simp [Parts.handles, Owned.handles, words_handles rest h] <;> rfl
  | .vacant _, h => by simp [Parts.wordsOnly] at h
  | .full (.float ..) _, h => by simp [Parts.wordsOnly] at h
  | .full .unit _, h => by simp [Parts.wordsOnly] at h
  | .full (.keyed _) _, h => by simp [Parts.wordsOnly] at h
  | .full (.handle _) _, h => by simp [Parts.wordsOnly] at h
  | .full (.agg ..) _, h => by simp [Parts.wordsOnly] at h

/-- What follows a shaped storage's slots holds no handle: nothing, or a run
of segments' boundaries. -/
private theorem after_handles {t : Ty} {len cap : Int} :
    ∀ rest : Parts, afterSlots tc t len cap rest = true → rest.handles = []
  | .nil, _ => rfl
  | .full (.agg _ _ bounds) .nil, h => by
    simp only [afterSlots, Bool.and_eq_true] at h
    simp [Parts.handles, Owned.handles, words_handles bounds h.2] <;> rfl
  | .vacant _, h => by simp [afterSlots] at h
  | .full (.int ..) _, h => by simp [afterSlots] at h
  | .full (.float ..) _, h => by simp [afterSlots] at h
  | .full .unit _, h => by simp [afterSlots] at h
  | .full (.keyed _) _, h => by simp [afterSlots] at h
  | .full (.handle _) _, h => by simp [afterSlots] at h
  | .full (.agg ..) (.vacant _), h => by simp [afterSlots] at h
  | .full (.agg ..) (.full ..), h => by simp [afterSlots] at h

private theorem exists_cons {α : Type} (a : α) (l : List α) (p : α → Prop) :
    (∃ x, x ∈ a :: l ∧ p x) ↔ p a ∨ ∃ x, x ∈ l ∧ p x := by
  constructor
  · intro ⟨x, hx, hp⟩
    cases List.mem_cons.mp hx with
    | inl h => exact .inl (h ▸ hp)
    | inr h => exact .inr ⟨x, h, hp⟩
  · intro h
    cases h with
    | inl h => exact ⟨a, List.mem_cons.mpr (.inl rfl), h⟩
    | inr h => exact h.elim fun x hx => ⟨x, List.mem_cons.mpr (.inr hx.1), hx.2⟩

private theorem walk_keyed (ih : ∀ t v, fitsF tc n t v [] = true → Visits (walkF tc n t v) v)
    (e : Ty) (o : ObjId) : ∀ (s : Sparse) (start : Nat),
    Sparse.fits (fitsF tc n e) [] s start = true →
      ((∃ c ∈ s.cells start, o ∈ (match c.2 with
        | .nil => []
        | _ => walkF tc n e (.agg false 1 c.2))) ↔ o ∈ s.handles)
  | .nil, _, _ => by simp [Sparse.cells, Sparse.handles]
  | .cell k ps tail, start, h => by
    simp only [Sparse.fits, pathsUnder, List.filterMap_nil,
      show ([] : List Path).contains [] = false from rfl, Bool.false_or,
      Bool.and_eq_true] at h
    have ht := walk_keyed ih e o tail (start + k + 1) h.2
    cases ps with
    | nil => cases h.1
    | full v rest | vacant rest =>
      have hp := ih e _ h.1 o
      simp only [Sparse.handles, List.mem_append]
      exact (exists_cons _ _ _).trans (or_congr hp ht)

/-- The order of the entries does not change what a release of a map visits. -/
private theorem walk_ordered (ih : ∀ t v, fitsF tc n t v [] = true → Visits (walkF tc n t v) v)
    (order : EntryOrder) (e : Ty) (o : ObjId) (s : Sparse)
    (h : Sparse.fits (fitsF tc n e) [] s 0 = true) :
    o ∈ Sparse.walk order (walkF tc n e) s ↔ o ∈ s.handles := by
  rw [← walk_keyed ih e o s 0 h]
  simp only [Sparse.walk, List.mem_flatMap, (order.perm _).mem_iff]
  exact Iff.rfl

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
          split at shape
          · rename_i hk
            have empty := hk.2
            have noHandles := words_handles ps (Bool.and_eq_true_iff.mp shape).1
            cases eq : tc.fields t with
            | nil => simp [walkParts, noHandles]
            | cons => simp [eq] at empty
          · exact walk_fields ih shape o
        | cons a ts =>
          simp only [hv] at shape
          cases ht : (a :: ts)[tag]? with
          | none => simp [ht] at shape
          | some us =>
            simp only [ht] at shape
            simp only [ht, Option.getD_some]
            exact walk_fields ih shape o
      | some e =>
        simp only [he, pathsUnder, List.filterMap_nil] at shape
        cases hk : tc.keyed t with
        | true =>
          simp only [hk, ↓reduceIte] at shape
          split at shape <;> try contradiction
          have hf := (Bool.and_eq_true_iff.mp shape).2
          simpa only [Parts.handles, Owned.handles, List.nil_append, List.append_nil]
            using walk_ordered ih tc.entryOrder e o _ hf
        | false =>
          simp only [hk, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at shape
          obtain ⟨hw, hs⟩ := shape
          unfold windowShapedExcept at hw
          split at hw
          · rename_i heq
            cases heq
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
            have hrest := after_handles _ hw.1.2
            simp only [Parts.handles, Owned.handles, hrest, List.nil_append, List.append_nil]
            apply walk_slots ih hs
            intro i v hi hg
            have hm := List.all_eq_true.mp hw.2 i (List.mem_range.mpr (hw.1.1.1 ▸ hi))
            simpa [pathsUnder, hg, List.contains_iff_mem] using hm
          · cases hw
    | keyed => simp [fitsF] at hf
    | _ => simp [walkF, Owned.handles]

theorem release_visits {t : Ty} {v : Owned} (h : fitsTy tc t v = true) :
    Visits (releaseWalk tc t v) v :=
  walk_visits tc _ t v h

end

/-! ## Replacing a place

An equality of sums accounts for both filling an empty slot and consuming
one without truncated subtraction. The only uniqueness requirement here
is on roots, not on the paths written by a row. -/

def heldCount (o : ObjId) : Option Held → Nat
  | none => 0
  | some h => h.handleList.count o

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
      exact ih (ps := r) (qs := u) hu
    | full v r =>
      rw [Parts.set?] at h
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
      have he := ih hu
      simp only [Parts.get?, Parts.handles, List.count_append]
      omega

private theorem sparse_count (o : ObjId) (x : Option Parts) :
    valueCount o (Sparse.unpack x) = Sparse.count o x := by
  cases x with
  | none => rfl
  | some ps => cases ps <;> rfl

private theorem keyed_set {s : Sparse} {i : Nat} {w : Option Owned} {v : Owned}
    (h : s.set? i w = some v) (o : ObjId) :
    v.handles.count o + valueCount o (s.get i) =
      s.handles.count o + valueCount o w := by
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [Sparse.get, ← Sparse.unpack_pack hu, sparse_count, sparse_count]
  exact Sparse.put_count o s i u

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
  -- Only a tail transfer queues a drop. Control.realizable excludes it.
  | _, .drop _ :: _ => False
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
    | drop _ => cases h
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
  source : m'.endedByHost = m.endedByHost
  insert : ∀ {s rest}, Ready s rest → Ready s (ps ++ rest)

theorem Ends.empty (m : Machine P) : Ends m m [] [] :=
  ⟨fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, fun h => h⟩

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
        refine ⟨one_balance ho (by simpa using hn) s, ?_, ?_, ?_, ?_, ?_, ?_, ins⟩
        · have hk := kinds_set ho v rfl
          unfold Machine.emit
          split <;> exact hk
        all_goals unfold Machine.emit; split <;> rfl
      split at h
      · cases h
        exact base _ (fun hq => ⟨by simp, hq⟩)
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
          b.walks.trans a.walks, b.strands.trans a.strands, b.ended.trans a.ended,
          b.source.trans a.source, ?_⟩
        · intro q
          rw [← a.balance q, ← b.balance q]
          change m'.outstanding q + ([o] ++ os).count q = _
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
  registered : ∀ o w, (o, w) ∈ m.walks → (m.obj? o).isSome = true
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
    rw [hw] at ha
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
  program : m.endedByHost = false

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
  split at h <;> exact ⟨h.balance, h.kinds, h.store, h.walks, h.strands, h.ended, h.source, h.insert⟩

private def walked (w : Owned → List ObjId) : Held → List ObjId
  | .owned x => w x
  | _ => []

private theorem release_ends {s : StrandId} {p : Place} {w : Owned → List ObjId}
    {ps : List Pending} {t : Store} {v : Held} (hg : m.store.get? p = some v)
    (hp : m.store.put p none = some t)
    (h : release w m s p = .ok (m', ps)) :
    Ends {m with store := t} m' (walked w v) ps := by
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
      let os := walked w v
      have he : Ends {m with store := t} m' os ps := release_ends hg hp h
      have hs : m'.store = t := he.store
      obtain ⟨hat, ht⟩ := active_clear ha.active hg hp
      refine ⟨⟨?_, hs.symm ▸ hat, ?_, ?_, he.source.trans ha.program⟩, he.strands, by rw [hs, ht], ?_⟩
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
        rw [hg, show heldCount o none = 0 from rfl] at hd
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
        split <;> exact ⟨hb, hk, rfl, rfl, rfl, rfl, rfl, fun hq => hq⟩
      have hu : Account u := by
        refine ⟨ha.table.keep he.kinds he.walks (by rw [he.store]; simp), ?_, ?_, ?_,
          he.source.trans ha.program⟩
        · rw [he.store]; exact ha.active
        · intro q
          have eq : u.outstanding q = m.outstanding q := he.balance q
          rw [eq]; exact ha.bound q
        · intro q
          have eq : u.outstanding q = m.outstanding q := he.balance q
          rw [eq, he.store, he.ended]; exact ha.balance q
      have hroot : ob.kind.root o = .state o := by rw [ha.table.shared o ob ho]; rfl
      simp only [hroot] at h
      split at h
      · rename_i w hw
        cases h
        refine ⟨hu, he.strands, congrArg Store.acts he.store, ?_⟩
        have hq : Ready u.store rest := by rw [he.store]; exact hrest
        exact ready_state hq o w (fun v hv => hu.table.visits o w v hw hv)
      · cases h

/-! ## A row before its control -/

/-- Writes of the row keep existing activations and cannot touch a
shared object's state, since the strand has no holding. -/
structure RowStore (s t : Store) : Prop where
  unique : Unique t
  active : Active t
  acts : t.acts = s.acts
  state : ∀ o, t.root? (.state o) = s.root? (.state o)

theorem RowStore.write {s t u : Store} (h : RowStore s t) {a : Access} {v : Option Held}
    (ha : a.defined t [] = true) (hp : t.put a.place v = some u) : RowStore s u := by
  obtain ⟨w, rfl, _⟩ := put_root_value hp
  have he := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ha).1).1
  have hx := (Bool.and_eq_true_iff.mp ha).2
  refine ⟨unique_set h.unique _ _, h.active.set w ?_, by cases w <;> exact h.acts, ?_⟩
  · intro act x hb
    have hn := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp he).1).1
    simpa [Store.rootExists, hb] using hn
  · intro o
    have hn : Root.state o ≠ a.place.root := by
      intro eq
      simp [Access.admitted, ← eq] at hx
    rw [Store.root?_setRoot_other _ _ hn, h.state]

theorem row_store {r : StrandReach} (hn : r.writeHolding = []) {s : Store}
    (row : Row P) {t u : Store} {as es : List RowEvent} {ctl : Control P}
    (h : RowStore s t) (he : execRow r row t as = .ok u es ctl) : RowStore s u := by
  induction row generalizing t as with
  | finish c => cases he; exact h
  | outside => cases he
  | read p k ih =>
    simp only [execRow] at he
    split at he
    · exact ih _ h he
    · cases he
  | consume p k mark ih =>
    simp only [execRow, hn] at he
    split at he
    · rename_i hd _ hp
      exact ih _ (h.write hd hp) he
    · cases he
  | write p v next ih =>
    simp only [execRow, hn] at he
    split at he
    · rename_i hd hp
      exact ih (h.write hd hp) he
    · cases he
  | claim p update k ih =>
    simp only [execRow, hn] at he
    split at he
    · rename_i hd _
      split at he
      · exact ih _ h he
      · split at he
        · rename_i hp
          exact ih _ (h.write hd hp) he
        · cases he
    · cases he

/-- The row has handed some handles to the control. They still count
until the control installs them in the store or the end status. -/
structure Carried (m : Machine P) (os : List ObjId) : Prop where
  table : Table m
  active : Active m.store
  unique : Unique m.store
  bound : ∀ o, m.outstanding o ≤ 1
  balance : ∀ o, m.outstanding o = (storeHandles m.store).count o + os.count o
  openRun : m.ended = none
  record : m.record = true
  program : m.endedByHost = false

theorem Carried.done {os : List ObjId} (h : Carried m os) (hn : os = []) : Account m := by
  refine ⟨h.table, h.active, h.bound, ?_, h.program⟩
  intro o
  rw [h.balance, hn, h.openRun]
  rfl

theorem Carried.claim {os : List ObjId} (h : Carried m os) {o : ObjId} {ob : Obj}
    (ho : m.obj? o = some ob) : Carried (m.setObj o {ob with claims := ob.claims + 1}) os := by
  let v := {ob with claims := ob.claims + 1}
  have he : ∀ q, (m.setObj o v).outstanding q = m.outstanding q := by
    intro q
    rw [ReleaseTrace.outstanding_set ho]
    split
    · subst q; simp [v, Machine.outstanding, ho]
    · rfl
  refine ⟨h.table.keep (kinds_set ho v rfl) rfl (fun _ _ hv => hv), h.active, h.unique,
    fun q => Nat.le_trans (Nat.le_of_eq (he q)) (h.bound q),
    fun q => (he q).trans (h.balance q), h.openRun, h.record, h.program⟩

theorem claims {os : List ObjId} (h : Carried m os) (hb : ReleaseTrace.bounded m) (as : List Access) :
    Carried (m.noteClaims as) os ∧ ReleaseTrace.bounded (m.noteClaims as) ∧
    (m.noteClaims as).store = m.store ∧ (m.noteClaims as).origins = m.origins := by
  induction as generalizing m with
  | nil => exact ⟨h, hb, rfl, rfl⟩
  | cons a as ih =>
    unfold Machine.noteClaims at ih ⊢
    rw [List.foldl_cons]
    split <;> (try split) <;> try exact ih h hb
    rename_i ob ho
    exact ih (h.claim ho) (ReleaseTrace.bounded_set hb _ _)

theorem after_row {s : StrandId} {store : Store} {evs : List RowEvent} {os : List ObjId}
    (h : Account m) (hb : ReleaseTrace.bounded m) (hr : m.record = true) (hend : m.ended = none)
    (hs : RowStore m.store store) (hp : (storeHandles store ++ os).Perm (storeHandles m.store)) :
    let u := m.afterRow s store evs
    Carried u os ∧ ReleaseTrace.bounded u ∧ u.store = store ∧ u.origins = m.origins := by
  let t := {m with store := store}
  have ht : Carried t os := by
    refine ⟨h.table.keep (fun _ => rfl) rfl ?_, hs.active, hs.unique, h.bound, ?_, hend, hr, h.program⟩
    · intro o v hv
      rw [← hs.state o]
      exact hv
    · intro o
      have eq := hp.count_eq o
      rw [List.count_append] at eq
      change m.outstanding o = (storeHandles store).count o + os.count o
      rw [eq, h.balance, hend]
      rfl
  let ks := evs.map RowEvent.toEvKind
  have he : (t.emit s ks).store = store ∧ (t.emit s ks).origins = m.origins ∧
      Carried (t.emit s ks) os ∧ ReleaseTrace.bounded (t.emit s ks) := by
    unfold Machine.emit
    split <;> exact ⟨rfl, rfl, ⟨ht.table.keep (fun _ => rfl) rfl (fun _ _ hv => hv),
      ht.active, ht.unique, ht.bound, ht.balance, ht.openRun, ht.record, ht.program⟩, hb⟩
  obtain ⟨hu, hb', hst, hor⟩ := claims he.2.2.1 he.2.2.2 (RowEvent.accesses evs)
  exact ⟨hu, hb', hst.trans he.1, hor.trans he.2.1⟩

/-! ## Installing arguments and removing an activation -/

structure Installed (s t : Store) (os : List ObjId) : Prop where
  active : Active t
  state : ∀ o, t.root? (.state o) = s.root? (.state o)
  count : ∀ o, (storeHandles t).count o = (storeHandles s).count o + os.count o

theorem Carried.install {os : List ObjId} {t : Store} (h : Carried m os)
    (hi : Installed m.store t os) : Account {m with store := t} := by
  refine ⟨h.table.keep (fun _ => rfl) rfl ?_, hi.active, h.bound, ?_, h.program⟩
  · intro o v hv
    rw [← hi.state o]
    exact hv
  · intro o
    change m.outstanding o = (storeHandles t).count o + heldCount o m.ended
    rw [hi.count, h.openRun, h.balance]
    rfl

private def bind (act : ActId) (s : Store) (args : List (String × Held)) : Store :=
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

private def keep (act : ActId) (r : Root) : Bool :=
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

theorem drop_get (s : Store) (a : ActId) (p : Place) (h : keep a p.root = true) :
    (s.dropActivation a).get? p = s.get? p := by
  simp only [Store.get?, dropped_root, h, ↓reduceIte]

private theorem no_handles {v : Owned} (h : v.releaseWork = false) : v.handles = [] := by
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

/-- A return or creation writes a binding of an existing activation.
A claim is the only kind of write admitted on a word. -/
theorem write_binding {s : Store} {p : Place}
    (h : ({kind := .write, place := p} : Access).defined s [] = true) :
    ∃ a x, p.root = .binding a x ∧ a ∈ s.acts := by
  have hx := (Bool.and_eq_true_iff.mp h).2
  have he := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  have ha := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp he).1).1
  cases hr : p.root <;> simp [Access.admitted, hr] at hx
  exact ⟨_, _, rfl, by simpa [Store.rootExists, hr] using ha⟩

def EmptyAt (s : Store) (p : Place) : Prop :=
  ∀ h, s.get? p = some h → h.releaseWork = false

theorem empty_count {s : Store} {p : Place} (h : EmptyAt s p) (o : ObjId) :
    heldCount o (s.get? p) = 0 := by
  cases hg : s.get? p with
  | none => rfl
  | some v => simp [heldCount, no_held_handles (h v hg)]

theorem installed_write {s t : Store} {p : Place} {v : Owned}
    (hu : Unique s) (ha : Active s) (hd : ({kind := .write, place := p} : Access).defined s [] = true)
    (hp : s.put p (some (.owned v)) = some t) (he : EmptyAt s p) :
    Installed s t v.handles ∧ t.acts = s.acts := by
  obtain ⟨a, x, hr, hm⟩ := write_binding hd
  have hc := put_count hu hp
  obtain ⟨w, rfl, _⟩ := put_root_value hp
  refine ⟨⟨ha.set w ?_, ?_, ?_⟩, by cases w <;> rfl⟩
  · intro b y hb
    rw [hr] at hb
    cases hb
    exact hm
  · intro o
    exact Store.root?_setRoot_other _ _ (by rw [hr]; intro h; cases h)
  · intro o
    have h := hc o
    rw [empty_count he, Nat.add_zero] at h
    exact h

/-! ## What the ownership judgments give a control -/

/-- A control's obligations on the intermediate store, after its row's
events and before it installs any carried handles. -/
def Allows (s : Store) (f : Frame P) (callers : List (Frame P)) : Control P → Prop
  | .goto _ => True
  | .call _ args _ _ => (args.map Prod.fst).Nodup
  | .ret r => r.length ≤ 1 ∧ ∀ p ∈ f.dests, ∀ a x, p.root = .binding a x →
      a ∈ callers.map Frame.act → EmptyAt s p
  | .create .shared w v d _ =>
    (∃ x, d = Place.binding f.act x) ∧ EmptyAt s d ∧ Visits (w v) v
  | .scopeExit _ rel _ =>
    ∀ (k : Nat) (q : Place) (w : Owned → List ObjId), rel[k]? = some (q, w) →
      ∀ v, (s.releasedBefore rel k).get? q = some (.owned v) → (w v).Perm v.handles
  | _ => False

section
variable {Ty C : Type} [DecidableEq Ty] [Code C P]
  {R : Realized C P Ty} {st : Strand P} {f : Frame P} {callers : List (Frame P)}

private theorem hole_empty {tc : TypeCells Ty} {val : Valuation} {store : Store} {trace : History}
    {rt : Root → Option Ty} {b : Body Ty} {act : ActId} {holes releasing : List Place} {a : AState Ty}
    (h : frameAgrees tc val store trace rt b act holes releasing a = true)
    {p : Place} (hp : p ∈ holes) {x : String} (hx : p.root = .binding act x) :
    EmptyAt store p := by
  unfold frameAgrees at h
  simp only [Bool.and_eq_true] at h
  have ho := (Bool.and_eq_true_iff.mp h.1.1.2).2
  have he := List.all_eq_true.mp ho p hp
  intro v hv
  simpa [hx, hv] using he

omit [Code C P] in
private theorem waiting_hole {frames : List (Frame P)} {holes : List Place} {p : Place}
    {act : ActId} {x : String} (hx : p.root = .binding act x)
    (hs : R.SuspendedAgree m frames holes f callers) (hp : p ∈ holes ++ f.dests)
    (ha : act ∈ callers.map Frame.act) : EmptyAt m.store p := by
  induction callers generalizing holes f with
  | nil => simp at ha
  | cons g rest ih =>
    rcases List.mem_cons.mp ha with he | hm
    · change act = g.act at he
      subst act
      obtain ⟨_, _, _, _, _, _, _, hg⟩ := hs.1
      exact hole_empty hg hp hx
    · exact ih hs.2.2.2 (List.mem_append_left _ hp) hm

private theorem call_names {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty}
    {nodeOf : P → Option (Nat × Nat)} {val : Valuation} {a : AState Ty} {evs : List (Ev Ty)}
    {store : Store} {act : ActId} {entry resume : P} {args : List (String × Held)} {dest : List Place}
    (hn : namesFormed prog = true)
    (hc : controlMatches c fn prog nodeOf val a evs store act (.call entry args dest resume) = true) :
    (args.map Prod.fst).Nodup := by
  have hp : ∀ k : Nat, ((prog[k]?).map Body.boundNames |>.getD []).Nodup := by
    intro k
    cases hb : prog[k]? with
    | none => simp
    | some b =>
      have h := List.all_eq_true.mp hn b (List.mem_of_getElem? hb)
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  unfold controlMatches at hc
  generalize nodeReleases c a evs = pair at hc
  obtain ⟨rels, ends⟩ := pair
  simp only [Bool.and_eq_true] at hc
  have hk := hc.2
  split at hk
  · simp only [Bool.and_eq_true, beq_iff_eq] at hk
    rw [hk.1.1.2]
    exact hp _
  · simp only [Bool.and_eq_true, beq_iff_eq] at hk
    rw [hk.1.1.2]
    exact hp _
  · contradiction

/-- Chapter 7's return event carries one optional source. Its realization
checks the length of the machine's ordered result list against that source. -/
private theorem return_count {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty}
    {nodeOf : P → Option (Nat × Nat)} {val : Valuation} {a : AState Ty} {evs : List (Ev Ty)}
    {store : Store} {act : ActId} {r : List Owned}
    (hc : controlMatches c fn prog nodeOf val a evs store act (.ret r) = true) :
    r.length ≤ 1 := by
  unfold controlMatches at hc
  generalize nodeReleases c a evs = pair at hc
  obtain ⟨rels, ends⟩ := pair
  have hk := (Bool.and_eq_true_iff.mp hc).2
  split at hk
  · rw [beq_iff_eq.mp hk]
    exact (show ∀ {α : Type} (src : Option α), src.toList.length ≤ 1 by
      intro α src
      cases src <;> simp) _
  · contradiction

private theorem last_split {α : Type} {e : α} (xs : List α) (h : xs.getLast? = some e) :
    xs = xs.dropLast ++ [e] := by
  induction xs with
  | nil => cases h
  | cons a l ih =>
    cases l with
    | nil => cases h; rfl
    | cons b l => exact congrArg (List.cons a) (ih h)

private theorem creation_facts {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty}
    {nodeOf : P → Option (Nat × Nat)} {val : Valuation} {a : AState Ty} {node : Node Ty}
    {store : Store} {act : ActId} {w : Owned → List ObjId} {v : Owned} {d : Place} {n : P}
    (hf : nodeFormed c a node.evs = true)
    (hc : controlMatches c fn prog nodeOf val a node.evs store act (.create .shared w v d n) = true) :
    node.transfers = false ∧ (∃ x, d = Place.binding act x) ∧ Visits (w v) v := by
  unfold controlMatches at hc
  generalize nodeReleases c a node.evs = pair at hc
  obtain ⟨rels, ends⟩ := pair
  have hk := (Bool.and_eq_true_iff.mp hc).2
  split at hk
  · rename_i x src t hl
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    refine ⟨?_, ⟨x, hk.1.2⟩, ?_⟩
    · have hd : node.evs.dropLast.all (fun e => !e.endsStep) = true := by
        unfold nodeFormed at hf
        simp only [Bool.and_eq_true, and_assoc] at hf
        exact hf.1
      unfold Node.transfers
      rw [last_split _ hl, List.any_append]
      have ht : ∀ e ∈ node.evs.dropLast, e.endsStep = false := by
        simpa using hd
      simp only [List.any_cons, List.any_nil, Ev.isTransfer, Bool.or_false]
      apply List.any_eq_false.mpr
      intro e he
      have hn := ht e he
      cases e <;> simp [Ev.endsStep, Ev.isTransfer] at hn ⊢
    · rw [hk.1.1.1]
      exact release_visits hk.1.1.2
  · contradiction

theorem allows_control (hseq : R.prog.sequential = true) (hRow : RowEventsAgree) (hWait : SuspendedFramesAgree)
    (hRun : ∀ m, R.Reached m → R.AgreedRun m) (hFrames : R.ReachableFrames) (hExit : ExitsWalkTheirType R)
    {s : StrandId} {store : Store} {es : List RowEvent} {ctl : Control P}
    (hr : R.Reached m) (run : RunningFrame R.code R.env m s st f) (hfr : st.frames = f :: callers)
    (hex : R.result m st f = .ok store es ctl) (hst : (m.afterRow s store es).store = store) :
    Allows store f callers ctl := by
  obtain ⟨fn, j, hn, hz⟩ := realizes_at hr.1 run
  unfold Realized.result at hex
  rw [hex] at hz
  obtain ⟨c, a, node, hnode, acts, hleaves⟩ := stepRealizes_ok hz
  clear hleaves
  have hc := (Bool.and_eq_true_iff.mp acts).2
  have hform := nodeFormed_of_programFormed hr.1.2.1 hnode
  obtain ⟨b, hb, hi, hj, rfl⟩ := nodeAt?_some hnode
  have ha := Realized.stateAt_of (R := R) hb hi
  have hs := (hFrames m hr).2 run.2.1 s st run.2.2.1
  rw [run.2.2.2.1, hfr] at hs
  have hf : R.FrameAgreesAt m st.frames f [] [] := by rw [hfr]; exact hs.1
  have hw : R.SuspendedAgree m st.frames [] f callers := by rw [hfr]; exact hs.2
  have hkind := stepRealizes_realizable hseq hz
  cases ctl
  case goto => trivial
  case call =>
    exact call_names hr.1.2.2.2.2.2.2.2.2.1 hc
  case scopeExit ends rel n =>
    intro k q w hk
    exact (hExit m s st f fn j b node a store es ends rel n run hn hb hj ha hex k q w hk).2
  case ret r =>
    refine ⟨return_count hc, ?_⟩
    intro p hd act x hx hm
    have he := hWait C P Ty R m s st f callers store es (.ret r) hr run hfr hf hw (hRun m hr) hex
    have hp : p ∈ (Control.ret (P := P) r).pendingDest ++ f.dests :=
      List.mem_append_right _ hd
    rw [← hst]
    exact waiting_hole (R := R.valuedAt m) hx he hp hm
  case create k w v d n =>
    cases k with
    | shared =>
      obtain ⟨hnt, hd, hv⟩ := creation_facts (node := node) hform hc
      obtain ⟨x, hx⟩ := hd
      refine ⟨⟨x, hx⟩, ?_, hv⟩
      obtain ⟨_, hpass⟩ := Joins.final_pass hr.1.1 hr.1.2.1 hb
      have hout := Realized.outAt_of (R := R) hb
        (hpass.atNode (List.getElem?_eq_some_iff.mp hj).1).after
      obtain ⟨fn', j', b', a', hn', hb', ha', hag⟩ := hf
      rw [hn] at hn'
      cases hn'
      rw [hb] at hb'
      cases hb'
      rw [ha] at ha'
      cases ha'
      have after := hRow C P Ty R m s st f fn j b node a _ store es (.create .shared w v d n)
        hr run hn hb hj hnt ha hout hag hex
      exact hole_empty after (by simp [Control.pendingDest]) (x := x) (by rw [hx]; rfl)
    | _ => cases hkind
  all_goals cases hkind

end

/-! ## Creation and result writes -/

theorem Account.copy (h : Account m) (hs : m'.store = m.store) (ho : m'.objects = m.objects)
    (hw : m'.walks = m.walks) (he : m'.ended = m.ended)
    (hsrc : m'.endedByHost = m.endedByHost) : Account m' := by
  have hk : ∀ o, m'.obj? o = m.obj? o := by simp [Machine.obj?, ho]
  refine ⟨h.table.keep (fun o => by rw [hk]) hw (by rw [hs]; simp), ?_, ?_, ?_,
    hsrc.trans h.program⟩
  · rw [hs]; exact h.active
  · intro o
    simpa only [Machine.outstanding, hk] using h.bound o
  · intro o
    simpa only [Machine.outstanding, hk, hs, he] using h.balance o

theorem Carried.emit {os : List ObjId} (h : Carried m os) (s : StrandId) (es : List EvKind) :
    Carried (m.emit s es) os := by
  simp only [Machine.emit, h.record, ite_true]
  exact ⟨h.table.keep (fun _ => rfl) rfl (fun _ _ hv => hv), h.active, h.unique,
    h.bound, h.balance, h.openRun, rfl, h.program⟩

def created (m : Machine P) (o : ObjId) (w : Owned → List ObjId) (v : Owned) : Machine P :=
  { m with store := m.store.setRoot (.state o) (some (.owned v)),
           objects := m.objects ++ [(o, {kind := .shared, handles := 1})],
           walks := m.walks ++ [(o, w)] }

/-- Creation first moves the state into a fresh root. The only handle
still in transit is the one it just issued. -/
theorem create_state {o : ObjId} {w : Owned → List ObjId} {v : Owned}
    (h : Carried m v.handles) (hf : ∀ ob, (o, ob) ∉ m.objects) (hv : Visits (w v) v) :
    Carried (created m o w v) [o] := by
  let t := created m o w v
  have ho : m.obj? o = none := by
    have hn : m.objects.find? (·.1 == o) = none := by
      apply List.find?_eq_none.mpr
      rintro ⟨q, ob⟩ hq
      simp only [beq_iff_eq]
      intro he
      subst q
      exact hf ob hq
    simp [Machine.obj?, hn]
  have hs : m.store.root? (.state o) = none := by
    cases he : m.store.root? (.state o) with
    | none => rfl
    | some a => have := h.table.state o a he; simp [ho] at this
  have hf' : ∀ u, (o, u) ∉ m.walks := by
    intro u hu
    have := h.table.registered o u hu
    simp [ho] at this
  have obj : ∀ q, t.obj? q = if q = o then some {kind := .shared, handles := 1} else m.obj? q :=
    fun q => ReleaseTrace.lookup_new _ _ q _ hf
  have walk : ∀ q, t.walk? q = if q = o then some w else m.walk? q :=
    fun q => ReleaseTrace.lookup_new _ _ q _ hf'
  have state : ∀ q, t.store.root? (.state q) =
      if q = o then some (.owned v) else m.store.root? (.state q) := by
    intro q
    by_cases he : q = o
    · subst q
      rw [ite_eq_left rfl]
      exact Store.root?_setRoot_self _ _ _
    · rw [ite_eq_right he]
      exact Store.root?_setRoot_other _ _ (by simp [he])
  change Carried t [o]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, h.active.set _ ?_, unique_set h.unique _ _, ?_, ?_, h.openRun, h.record, h.program⟩
  · intro q ob hb
    rw [obj] at hb
    split at hb
    · cases hb; rfl
    · exact h.table.shared q ob hb
  · intro q a ha
    rw [state] at ha
    rw [obj]
    split
    · rfl
    · rename_i he
      rw [ite_eq_right he] at ha
      exact h.table.state q a ha
  · intro q u hu
    rw [obj]
    split
    · rfl
    · rename_i he
      rcases List.mem_append.mp hu with hm | hm
      · exact h.table.registered q u hm
      · cases List.mem_singleton.mp hm; exact (he rfl).elim
  · intro q u x hu hx
    rw [walk] at hu
    rw [state] at hx
    by_cases he : q = o
    · rw [ite_eq_left he] at hu hx
      cases hu; cases hx; exact hv
    · rw [ite_eq_right he] at hu hx
      exact h.table.visits q u x hu hx
  · intro a x he; cases he
  · intro q
    by_cases he : q = o
    · simp [Machine.outstanding, obj, he]
    · simpa only [Machine.outstanding, obj, ite_eq_right he] using h.bound q
  · intro q
    have hc := set_count h.unique (.state o) (some (.owned v)) q
    rw [hs, heldCount, Nat.add_zero] at hc
    have eq : (storeHandles t.store).count q = m.outstanding q := hc.trans (h.balance q).symm
    rw [eq]
    by_cases he : q = o
    · subst q; simp [Machine.outstanding, obj, ho]
    · simp [Machine.outstanding, obj, he, Ne.symm he]

structure Written (m m' : Machine P) : Prop where
  account : Account m'
  strands : m'.strands = m.strands
  acts : m'.store.acts = m.store.acts

theorem write_result {v : Owned} {s : StrandId} {d : Place}
    (h : Carried m v.handles)
    (hempty : ∀ a x, d.root = .binding a x → a ∈ m.store.acts → EmptyAt m.store d)
    (hw : lifecycleWrite m s [] d (.owned v) = .ok m') : Written m m' := by
  simp only [lifecycleWrite] at hw
  split at hw
  · rename_i t hd hp
    obtain ⟨a, x, hr, hm⟩ := write_binding hd
    obtain ⟨hi, ht⟩ := installed_write h.unique h.active hd hp (hempty a x hr hm)
    have ha := h.install hi
    cases hw
    simp only [Machine.emit, h.record, ite_true]
    exact ⟨ha.copy rfl rfl rfl rfl rfl, rfl, ht⟩
  · cases hw

theorem create_result {o : ObjId} {w : Owned → List ObjId} {v : Owned} {d : Place} {s : StrandId}
    {a : ActId} {x : String} (h : Carried m v.handles) (hf : ∀ ob, (o, ob) ∉ m.objects)
    (hd : d = Place.binding a x) (he : EmptyAt m.store d) (hv : Visits (w v) v)
    (hc : create m s [] o .shared w v d = .ok m') : Written m m' := by
  let t := created m o w v
  let es := [EvKind.create o, .access {kind := .write, place := ⟨.state o, []⟩}]
  have ht : Carried (t.emit s es) (Owned.handle o).handles := (create_state h hf hv).emit _ _
  have hr : t.record = true := h.record
  have hs : (t.emit s es).store = t.store := by simp only [Machine.emit, hr, ite_true]
  have hempty : EmptyAt (t.emit s es).store d := by
    rw [hs]
    intro y hy
    apply he y
    have hne : d.root ≠ .state o := by rw [hd]; intro eq; cases eq
    rw [← Store.get?_setRoot_other m.store (some (.owned v)) hne]
    exact hy
  have hw := write_result (v := .handle o) (s := s) (d := d) ht (fun _ _ _ _ => hempty) hc
  refine ⟨hw.account, ?_, ?_⟩
  · rw [hw.strands, Machine.emit_strands]; rfl
  · rw [hw.acts, hs]; rfl

theorem drop_carried {os : List ObjId} (h : Carried m os) (a : ActId)
    (hn : (m.store.held a []).any Held.releaseWork = false) :
    Carried (m.dropActivation a) os := by
  refine ⟨h.table.keep (fun _ => rfl) rfl ?_, drop_active h.active a,
    drop_unique h.unique a, h.bound, ?_, h.openRun, h.record, h.program⟩
  · intro o v hv
    change (m.store.dropActivation a).root? (.state o) = some v at hv
    simpa [dropped_root, keep] using hv
  · intro o
    change m.outstanding o = (storeHandles (m.store.dropActivation a)).count o + _
    rw [drop_handles hn, h.balance]

/-! ## A single realized strand -/

def Plain (st : Strand P) : Prop :=
  st.id = [] ∧ st.mode = .run ∧ st.redirect = [] ∧ st.holding = [] ∧
    st.within = [] ∧ st.result = none

theorem writes_nil {st : Strand P} (h : Plain st) : st.writes = [] := by
  simp [Strand.writes, Strand.reach, StrandReach.writeHolding, h.2.2.2.1, h.2.2.2.2.1]

theorem reached_id {st : Strand P} (h : Plain st) (p : Place) : st.reached p = p := by
  simp [Strand.reached, Strand.reach, h.2.2.2.1, h.2.2.1, Place.redirectBy]

def Covered (s : Store) (fs : List (Frame P)) : Prop :=
  ∀ a ∈ s.acts, a ∈ fs.map Frame.act

def Invariant (m : Machine P) : Prop :=
  Account m ∧ ∃ st, m.strands = [st] ∧ Plain st ∧ Covered m.store st.frames ∧ Ready m.store st.pending

theorem counted (h : Invariant m) : HandlesCountedIn m := by
  obtain ⟨ha, st, hs, ⟨_, hm, _, hh, _, hr⟩, _, _⟩ := h
  intro o ob ho _
  have he := ha.balance o
  simp only [Machine.outstanding, ho, Option.map_some, Option.getD_some] at he
  rw [he]
  unfold handlesHeld storeHandles
  rw [hs, ha.program]
  cases hjoin : m.joinsLater st.id <;> cases hend : m.ended <;>
    simp [hjoin, hm, hh, hr, heldCount, Mode.begun]

theorem resumed {st next : Strand P} (ha : Account m) (hs : m.strands = [st])
    (hid : st.id = next.id) (hn : Plain next) (hc : Covered m.store next.frames)
    (hr : Ready m.store next.pending) : Invariant (m.setStrand next) := by
  refine ⟨ha.copy rfl rfl rfl rfl rfl, next, ?_, hn, hc, hr⟩
  simp [Machine.setStrand, hs, hid]

theorem pending {st : Strand P} {p : Pending} {rest : List Pending} {e : List Effect}
    (ha : Account m) (hu : Unique m.store) (hs : m.strands = [st]) (hn : Plain st)
    (hc : Covered m.store st.frames) (hr : Ready m.store (p :: rest))
    (h : pendingStep m { st with steps := st.steps + 1, pending := rest } p = .next m' e) :
    Invariant m' := by
  have done : ∀ u ps, Resumes m u (ps ++ rest) →
      Invariant (u.setStrand {st with steps := st.steps + 1, pending := ps ++ rest}) := by
    intro u ps hres
    refine resumed hres.account (hres.strands.trans hs) rfl hn ?_ hres.ready
    intro a hx
    exact hc a (hres.acts ▸ hx)
  cases p with
  | drop _ => cases hr
  | release q w =>
    cases hx : release w m st.id q with
    | error _ => simp [pendingStep, hx] at h
    | ok r =>
      obtain ⟨u, ps⟩ := r
      simp only [pendingStep, hx] at h
      cases h
      exact done _ _ (release_account ha hu hr hx)
  | endOfLife o recv =>
    cases hx : endOfLife m st.id o recv with
    | error _ => simp [pendingStep, hx] at h
    | ok r =>
      obtain ⟨u, ps⟩ := r
      simp only [pendingStep, hx] at h
      cases h
      exact done _ _ (life_account ha hr hx)

theorem covered_drop {s : Store} {f : Frame P} {fs : List (Frame P)}
    (hc : Covered s (f :: fs)) : Covered (s.dropActivation f.act) fs := by
  intro a ha
  obtain ⟨hm, hn⟩ := List.mem_filter.mp ha
  rcases List.mem_cons.mp (hc a hm) with he | he
  · simp [he] at hn
  · exact he

private theorem return_write {st : Strand P} {f : Frame P} {fs : List (Frame P)}
    {p : Place} {v : Owned} {s : StrandId}
    (h : Carried m v.handles) (hs : m.strands = [st]) (hc : Covered m.store (f :: fs))
    (hn : (m.store.held f.act []).any Held.releaseWork = false)
    (he : ∀ a x, p.root = .binding a x → a ∈ fs.map Frame.act → EmptyAt m.store p)
    (hw : lifecycleWrite ((m.emit s (activationEnd m f.act)).dropActivation f.act)
      s [] p (.owned v) = .ok m') :
    Account m' ∧ m'.strands = [st] ∧ Covered m'.store fs := by
  let t := m.emit s (activationEnd m f.act)
  have ht : t.store = m.store := by simp [t, Machine.emit, h.record]
  have hd : ((m.emit s (activationEnd m f.act)).dropActivation f.act).store =
      m.store.dropActivation f.act := congrArg (·.dropActivation f.act) ht
  have hdrop := drop_carried (h.emit s (activationEnd m f.act)) f.act (by rw [ht]; exact hn)
  have hcov := covered_drop hc
  have hempty : ∀ a x, p.root = .binding a x → a ∈ (m.store.dropActivation f.act).acts →
      EmptyAt (m.store.dropActivation f.act) p := by
    intro a x hx ha y hy
    have hn' := (List.mem_filter.mp ha).2
    have hk : keep f.act p.root = true := by rw [hx]; exact hn'
    rw [drop_get _ _ _ hk] at hy
    exact he a x hx (hcov a ha) y hy
  have hr := write_result hdrop (by rw [hd]; exact hempty) hw
  refine ⟨hr.account, ?_, ?_⟩
  · exact hr.strands.trans ((Machine.emit_strands _ _ _).trans hs)
  · intro a ha
    rw [hr.acts, hd] at ha
    exact hcov a ha

private theorem write_one (m : Machine P) (s : StrandId) (d : Place) (v : Held) :
    writePairs m s [] [(d, v)] = lifecycleWrite m s [] d v := by
  rw [writePairs]
  cases lifecycleWrite m s [] d v <;> rfl

private theorem return_ok {st : Strand P} {f : Frame P} {fs : List (Frame P)}
    {env : Env} {as : List Access} {eff e : List Effect} {r : List Owned}
    (h : Carried m (Control.ret (P := P) r).carriedHandles)
    (hs : m.strands = [st]) (hn : Plain st) (hc : Covered m.store (f :: fs)) (hp : st.pending = [])
    (hfr : st.frames = f :: fs) (hal : Allows m.store f fs (.ret r))
    (hx : applyControl env m {st with steps := st.steps + 1} f fs (.ret r) as eff = .next m' e) :
    Invariant m' := by
  have hw := writes_nil hn
  have hd := reached_id hn
  obtain ⟨hlen, hempty⟩ := hal
  cases fs with
  | nil =>
    simp only [applyControl, hn.1, List.isEmpty_nil, Bool.true_and, ↓reduceIte] at hx
    split at hx
    · cases hx
    · cases hx
      simp only [Machine.emit, h.record, ite_true]
      refine ⟨⟨h.table.keep (fun _ => rfl) rfl (fun _ _ hv => hv), h.active, h.bound, ?_, h.program⟩,
        st, hs, hn, ?_, ?_⟩
      · intro o
        have he := h.balance o
        cases r with
        | nil => exact he
        | cons v vs =>
          cases vs with
          | nil =>
            change m.outstanding o = (storeHandles m.store).count o + v.handles.count o
            simpa [Control.carriedHandles] using he
          | cons _ _ => simp at hlen
      · change Covered m.store st.frames
        rw [hfr]; exact hc
      · change Ready m.store st.pending
        rw [hp]; trivial
  | cons g rest =>
    let t := m.emit st.id (activationEnd m f.act)
    have ht : t.store = m.store := by simp [t, Machine.emit, h.record]
    have hs' : t.strands = [st] := (Machine.emit_strands _ _ _).trans hs
    have hr : ({st with steps := st.steps + 1} : Strand P).writes = [] := hw
    have hr' : ∀ p, ({st with steps := st.steps + 1} : Strand P).reached p = p := hd
    have hcopies : st.redirect.map (·.2) = [] := by simp [hn.2.2.1]
    simp only [applyControl, List.isEmpty_cons, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      hcopies, hr] at hx
    split at hx
    · cases hx
    split at hx
    · cases hx
    rename_i hcount
    split at hx
    · cases hx
    rename_i hkeep
    have hk : (m.store.held f.act []).any Held.releaseWork = false := by simpa using hkeep
    split at hx
    · cases hx
    rename_i hrecv
    have hcov := covered_drop hc
    have hzero : (Control.ret (P := P) r).carriedHandles = [] →
        Account (t.dropActivation f.act) := by
      intro hz
      exact (drop_carried (h.emit _ _) _ (by rw [ht]; exact hk)).done hz
    have finish : ∀ u : Machine P, Account u → u.strands = [st] → Covered u.store (g :: rest) →
        Invariant (u.setStrand {st with steps := st.steps + 1, frames := g :: rest}) := by
      intro u hu hus huc
      refine resumed hu hus rfl hn huc ?_
      change Ready u.store st.pending
      rw [hp]; trivial
    cases hdest : f.dests with
    | nil =>
      have hz : (Control.ret (P := P) r).carriedHandles = [] := by
        cases r with
        | nil => rfl
        | cons v vs =>
          cases vs with
          | nil =>
            have hn' : v.releaseWork = false := by simpa [hdest] using hrecv
            simp [Control.carriedHandles, no_handles hn']
          | cons _ _ => simp at hlen
      simp only [hdest, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, writePairs] at hx
      cases hx
      exact finish _ (hzero hz) hs' (by change Covered (t.store.dropActivation f.act) _; rw [ht]; exact hcov)
    | cons d ds =>
      cases r with
      | nil => simp [hdest] at hcount
      | cons v vs =>
        cases vs with
        | cons _ _ => simp at hlen
        | nil =>
          have hds : ds = [] := by
            cases ds with
            | nil => rfl
            | cons _ _ => simp [hdest] at hcount
          subst ds
          have hv : Carried m v.handles := by simpa [Control.carriedHandles] using h
          simp only [hdest, List.isEmpty_cons, Bool.not_false, ↓reduceIte,
            List.map_cons, List.map_nil, hr',
            show [d].zip [Held.owned v] = [(d, Held.owned v)] from rfl, write_one] at hx
          split at hx
          · rename_i u hl
            obtain ⟨hu, hus, huc⟩ := return_write (v := v) hv hs hc hk (hempty d (by simp [hdest])) hl
            cases hx
            exact finish _ hu hus huc
          · cases hx

theorem control {env : Env} {st : Strand P} {f : Frame P} {fs : List (Frame P)}
    {ctl : Control P} {as : List Access} {eff e : List Effect}
    (h : Carried m ctl.carriedHandles) (hb : ReleaseTrace.bounded m)
    (hf : ∀ a ∈ m.store.acts, a.2 < (m.counts a.1).acts)
    (hs : m.strands = [st]) (hn : Plain st) (hc : Covered m.store (f :: fs))
    (hp : st.pending = []) (hfr : st.frames = f :: fs) (hal : Allows m.store f fs ctl)
    (hx : applyControl env m {st with steps := st.steps + 1} f fs ctl as eff = .next m' e) :
    Invariant m' := by
  have hw : ({st with steps := st.steps + 1} : Strand P).writes = [] := writes_nil hn
  have hd : ∀ p, ({st with steps := st.steps + 1} : Strand P).reached p = p := reached_id hn
  cases ctl
  case goto n =>
    simp only [applyControl] at hx
    cases hx
    refine resumed (h.done rfl) hs rfl hn hc ?_
    change Ready m.store st.pending
    rw [hp]; trivial
  case scopeExit ends rel n =>
    have hmap : rel.map (fun x => (({st with steps := st.steps + 1} : Strand P).reached x.1, x.2)) =
        rel := by
      simp [hd]
    simp only [applyControl, hmap, hw] at hx
    split at hx
    · rename_i had
      have hr : Ready m.store (st.pending ++ rel.map fun (p, w) => Pending.release p w) := by
        rw [hp, List.nil_append]
        exact ready_exit had hal
      have ha := h.done rfl
      split at hx
      · cases hx; exact resumed ha hs rfl hn hc hr
      · cases hx
        simp only [Machine.emit, h.record, ite_true]
        exact resumed (ha.copy rfl rfl rfl rfl rfl) hs rfl hn hc hr
    · cases hx
  case call entry args dest resume =>
    let act := (f.origin, (m.counts f.origin).acts)
    have fresh : act ∉ m.store.acts := fun hmem => Nat.lt_irrefl _ (hf act hmem)
    obtain ⟨hi, ht⟩ := bind_args (args := args) h.active h.unique fresh hal
    have ha := h.install hi
    simp only [applyControl, Machine.emit, h.record, ite_true] at hx
    cases hx
    refine resumed (ha.copy rfl rfl rfl rfl rfl) hs rfl hn ?_ ?_
    · intro a hm
      change a ∈ (bindArgs m.store act args).acts at hm
      rw [ht] at hm
      rcases List.mem_cons.mp hm with he | hm
      · exact List.mem_cons.mpr (Or.inl he)
      · exact List.mem_cons_of_mem _ (hc a hm)
    · change Ready (bindArgs m.store act args) st.pending
      rw [hp]; trivial
  case ret r => exact return_ok h hs hn hc hp hfr hal hx
  case create k w v d n =>
    cases k with
    | shared =>
      obtain ⟨⟨x, he⟩, hempty, hv⟩ := hal
      let o := (f.origin, (m.counts f.origin).creations)
      have fresh : ∀ ob, (o, ob) ∉ m.objects := fun ob hm => Nat.lt_irrefl _ (hb o ob hm)
      simp only [applyControl, hd, hw] at hx
      split at hx
      · rename_i u hu
        have hi := create_result (v := v) h fresh he hempty hv hu
        cases hx
        refine resumed (hi.account.copy rfl rfl rfl rfl rfl) (hi.strands.trans hs) rfl hn ?_ ?_
        · intro a hm
          exact hc a (hi.acts ▸ hm)
        · change Ready u.store st.pending
          rw [hp]; trivial
      · cases hx
    | _ => cases hal
  all_goals cases hal

/-! ## Induction from the entry activation -/

variable {C Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}

theorem start (c : C) : Invariant (Machine.start c : Machine P) := by
  have binding := Machine.start_root?_binding (P := P) c true
  have state := Machine.start_root?_state (P := P) c true
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, rfl⟩, {id := [], frames :=
    [{point := Code.entry c, act := ([], 0), origin := []}]}, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
  all_goals try simp only [Active, binding, state, storeHandles_start]
  all_goals simp [Machine.start, Machine.obj?, Machine.walk?, Machine.outstanding, heldCount, Covered, Ready]

theorem step (hseq : R.prog.sequential = true) (hWF : ReachableWellFormed) (hRow : RowEventsAgree)
    (hWait : SuspendedFramesAgree) (hRun : ∀ m, R.Reached m → R.AgreedRun m)
    (hFrames : R.ReachableFrames) (hKeep : RowsKeepHandles R) (hExit : ExitsWalkTheirType R)
    (hr : R.Reached m) (h : Invariant m) {s : StrandId} (hstep : stepBy R.code R.env m s = some m') :
    Invariant m' := by
  obtain ⟨u, e, hss⟩ := stepBy_next hstep
  have hm' : m' = commit u e := by
    unfold stepBy at hstep
    simp only [hss] at hstep
    split at hstep
    · exact (Option.some.inj hstep).symm
    · cases hstep
  suffices hu : Invariant u by
    subst m'
    exact ⟨hu.1.copy rfl rfl rfl rfl rfl, hu.2⟩
  obtain ⟨ha, x, hxs, hn, hcov, hready⟩ := h
  obtain ⟨hend, ⟨st, hs, hcomp⟩, hexh⟩ := stepStrand_next_shape hss
  have he := RunShape.strand_eq hxs hs
  subst x
  obtain ⟨_, hun, _, _, hb, hf, _⟩ := hWF C P R.code R.env m hr.2.2.1
  cases hp : st.pending with
  | cons p rest =>
    rw [stepStrand_pending hend hs hcomp hexh hp] at hss
    rw [hp] at hready
    exact pending ha hun hxs hn hcov hready hss
  | nil =>
    rw [stepStrand_row hend hs hcomp hexh hp hn.2.1] at hss
    have hreach : ({st with steps := st.steps + 1} : Strand P).reach = st.reach := rfl
    unfold rowStep at hss
    rw [hreach] at hss
    cases hfr : st.frames with
    | nil => simp [hfr] at hss
    | cons f fs =>
      have run : RunningFrame R.code R.env m s st f :=
        ⟨hr.2.2.1, hend, hs, hp, hn.2.1, fs, hfr⟩
      cases hex : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] with
      | stuck why => simp [hfr, hex] at hss
      | ok store evs ctl =>
        obtain ⟨fn, j, hnode, _⟩ := realizes_at hr.1 run
        have hkeep := (hKeep m s st f fn j store evs ctl run hnode hex).1
        have hstore := row_store (r := st.reach) (writes_nil hn) _ ⟨hun, ha.active, rfl, fun _ => rfl⟩ hex
        obtain ⟨hcar, hb', hst, hor⟩ := after_row (s := st.id) (evs := evs) ha hb (hFrames m hr).1
          hend hstore hkeep
        have hid : s = st.id := by
          simp only [Machine.strand?, hxs, List.find?_cons, List.find?_nil] at hs
          split at hs
          · rename_i he; exact (beq_iff_eq.mp he).symm
          · cases hs
        subst s
        have hal := allows_control hseq hRow hWait hRun hFrames hExit hr run hfr hex hst
        have hacts : (m.afterRow st.id store evs).store.acts = m.store.acts :=
          (congrArg Store.acts hst).trans hstore.acts
        have hf' : ∀ a ∈ (m.afterRow st.id store evs).store.acts,
            a.2 < ((m.afterRow st.id store evs).counts a.1).acts := by
          simp only [hacts, Machine.counts, hor]
          exact hf
        rw [hfr] at hcov
        have hc' : Covered (m.afterRow st.id store evs).store (f :: fs) := by
          unfold Covered
          rw [hacts]
          exact hcov
        have hs' : (m.afterRow st.id store evs).strands = [st] := by
          simp only [Machine.afterRow, Machine.noteClaims_strands, Machine.emit_strands, hxs]
        simp only [hfr, hex] at hss
        rw [← hfr] at hss
        exact control hcar hb' hf' hs' hn hc' hp hfr (by rw [hst]; exact hal) hss

theorem invariant_of_reached (hseq : R.prog.sequential = true) (hWF : ReachableWellFormed) (hRow : RowEventsAgree)
    (hWait : SuspendedFramesAgree) (hRun : ∀ m, R.Reached m → R.AgreedRun m) (hFrames : R.ReachableFrames)
    (hKeep : RowsKeepHandles R) (hExit : ExitsWalkTheirType R) (hr : R.Reached m) :
    Invariant m ∨ (m.ended.isSome = true ∧ HandlesCountedIn m) := by
  -- A host termination preserves the count directly. No strand can step
  -- again, so we no longer need the account for a program return.
  refine reaches_invariant (fun x => Invariant x ∨ (x.ended.isSome = true ∧ HandlesCountedIn x))
    (Or.inl (start R.code)) ?_ hr.2.2.1
  intro m₁ m₂ src hreach ih hs
  cases src with
  | host _ =>
    obtain ⟨t, ht, mode, _⟩ := reached_shape hseq hr.1 hreach
    exact (RunShape.no_production ht mode hs).elim
  | terminate =>
    obtain ⟨_, he, _⟩ := stepAt_terminate hs
    exact Or.inr ⟨by simp [he], HandlesCountedIn.terminate (ih.elim counted fun h => h.2) hs⟩
  | strand s =>
    change stepBy R.code R.env m₁ s = some m₂ at hs
    rcases ih with h | ⟨hend, _⟩
    · exact Or.inl (step hseq hWF hRow hWait hRun hFrames hKeep hExit
        ⟨hr.1, hr.2.1, hreach, hr.2.2.2⟩ h hs)
    · obtain ⟨_, _, hss⟩ := stepBy_next hs
      simp [(stepStrand_next_shape hss).1] at hend

end HandleCount

/-- At a return, agreement of the suspended frames after the row gives
the empty destination before the control writes the result. This uses
block F's row statement and both invariants along the run
(`Realized.AgreedRun`), independently of any race-freedom premise. -/
theorem countHandles_of_suspended (hWait : SuspendedFramesAgree)
    {C P Ty : Type} [Code C P] [DecidableEq Ty] (R : Realized C P Ty)
    (hRun : ∀ m, R.Reached m → R.AgreedRun m) : R.CountHandles := by
  intro hseq hWF hRow _ hFrames hKeep hExit m hr
  exact counted_of_reached (R := R)
    (fun _ hp => (HandleCount.invariant_of_reached hseq hWF hRow hWait hRun hFrames hKeep hExit hp).elim
      HandleCount.counted fun h => h.2) hr

end Kernel
