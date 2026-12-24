import Whitefoot.ConcurrencyProof.SerialLevels
import Whitefoot.ConcurrencyProof.FrameSample
import Whitefoot.ConcurrencyProof.JoinSegments
import Whitefoot.ConcurrencyProof.JoinChildSources

/-!
# A differing site just launched

The step that reaches a site the two levels treat differently starts the
members' strands at the level above and pushes their frames at the level
below. This file is about the level above alone. `newSite` is the site as
`LevelRelated` lists it right after that step, `newSite_open` says that it is
`LevelSite.Open`, and `newSite_lower` that putting it back on its starter's
stack gives what the launch in order leaves (`Lowered`).

No member has completed, so the reduction of the copies writes back what each
operation's cell holds and nothing to a mark's (`reduceNone`), and the first
member's copies in `varied` hold what the cells hold, so putting them in place
changes no cell either (`put_back`).
-/

namespace Kernel
namespace LaunchSite

open Launch (column childId childFrame childStrand columnAt columnMem columnSize copies copyNames
  records recordAt recordSize tick prepare Batch Launched Installed Running Valid takenExact
  orderedExact takenLaunch orderedLaunch reachedValid bindAbsent)

/-! ## Writing back what a place holds -/

private theorem set_join : ∀ (ps : Parts) (i : Nat) (qs : Parts),
    ps.set? i (ps.get? i).join = some qs → qs = ps
  | .nil, _, _, h => by simp [Parts.set?] at h
  | .vacant _, 0, _, h => (Option.some.inj h).symm
  | .full _ _, 0, _, h => (Option.some.inj h).symm
  | .vacant r, i + 1, _, h => by
    simp only [Parts.get?, Parts.set?] at h
    obtain ⟨rs, hs, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [set_join r i rs hs]
  | .full _ r, i + 1, _, h => by
    simp only [Parts.get?, Parts.set?] at h
    obtain ⟨rs, hs, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [set_join r i rs hs]

private theorem at_part (h : Bool) (t : Nat) (ps : Parts) (i : Nat) :
    (Owned.agg h t ps).at? [i] = (ps.get? i).join := by
  cases hg : ps.get? i with
  | none => simp [Owned.at?, hg]
  | some x => cases x <;> simp [Owned.at?, hg]

private theorem at_key (m : Sparse) (i : Nat) : (Owned.keyed m).at? [i] = m.get i := by
  cases hg : m.get i <;> simp [Owned.at?, hg]

/-- Setting the part at a path to what it holds, a value or none, changes
nothing. -/
private theorem setAt_back (path : Path) : ∀ v b : Owned, v.setAt path (v.at? path) = some b → b = v := by
  induction path with
  | nil => intro v b h; cases v <;> simp [Owned.setAt] at h
  | cons i rest ih =>
    intro v b h
    cases v with
    | agg hp t ps =>
      cases rest with
      | nil =>
        rw [at_part] at h
        simp only [Owned.setAt, List.isEmpty_nil, ↓reduceIte] at h
        obtain ⟨qs, hs, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [set_join ps i qs hs]
      | cons j l =>
        cases hg : ps.get? i with
        | none => simp [Owned.setAt, hg] at h
        | some x =>
          cases x with
          | none => simp [Owned.setAt, hg] at h
          | some c =>
            have e : (Owned.agg hp t ps).at? (i :: j :: l) = c.at? (j :: l) := by
              simp only [Owned.at?, hg]
            rw [e] at h
            cases hc : c.setAt (j :: l) (c.at? (j :: l)) with
            | none => simp [Owned.setAt, hg, hc] at h
            | some d =>
              have same := ih c d hc
              subst same
              simp only [Owned.setAt, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hg, hc] at h
              obtain ⟨qs, hs, rfl⟩ := Option.map_eq_some_iff.mp h
              rw [set_join ps i qs (by rw [hg]; exact hs)]
    | keyed s =>
      cases rest with
      | nil =>
        rw [at_key] at h
        simp only [Owned.setAt, List.isEmpty_nil, ↓reduceIte, Sparse.set_get] at h
        exact (Option.some.inj h).symm
      | cons j l =>
        cases hg : s.get i with
        | none => simp [Owned.setAt, hg] at h
        | some c =>
          have e : (Owned.keyed s).at? (i :: j :: l) = c.at? (j :: l) := by
            simp only [Owned.at?, hg]
          rw [e] at h
          cases hc : c.setAt (j :: l) (c.at? (j :: l)) with
          | none => simp [Owned.setAt, hg, hc] at h
          | some d =>
            have same := ih c d hc
            subst same
            simp only [Owned.setAt, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hg, hc] at h
            rw [← hg, Sparse.set_get] at h
            exact (Option.some.inj h).symm
    | _ => simp [Owned.setAt] at h

/-- `s` and `t` hold the same at every root and have the same activations. -/
def Same (s t : Store) : Prop := SameStore s t ∧ s.acts = t.acts

theorem Same.refl (s : Store) : Same s s := ⟨fun _ => rfl, rfl⟩

theorem Same.trans {s t u : Store} (a : Same s t) (b : Same t u) : Same s u :=
  ⟨fun r => (a.1 r).trans (b.1 r), a.2.trans b.2⟩

theorem Same.get {s t : Store} (h : Same s t) (p : Place) : s.get? p = t.get? p :=
  FrameStep.get?_of_root (h.1 p.root)

theorem Same.places {s t : Store} (h : Same s t) (p : Place) : s.placeExists p = t.placeExists p := by
  refine (PlaceFrame.by_root ?_ (h.1 p.root)).1
  cases p.root <;> simp [Store.rootExists, h.2]

theorem Same.defined {s t : Store} (h : Same s t) (a : Access) (hold : List ObjId) :
    a.defined s hold = a.defined t hold := by
  unfold Access.defined Store.holds
  rw [h.places, h.get]

/-- Writing back what a place holds, a value or none, keeps the store. -/
theorem put_back {s t : Store} {p : Place} (put : s.put p (s.get? p) = some t) : Same t s := by
  refine ⟨?_, FrameStep.put_acts put⟩
  intro q
  by_cases h : q = p.root
  · subst h
    obtain ⟨r, path⟩ := p
    cases path with
    | nil =>
      have e : s.setRoot r (s.root? r) = t := Option.some.inj put
      rw [← e]
      exact Store.root?_setRoot_self _ _ _
    | cons i l =>
      obtain ⟨v, v', y, root, hy, set, after⟩ := StorePut.putPart put
      have here : s.get? ⟨r, i :: l⟩ = (v.at? (i :: l)).map Held.owned := by
        simp only [Store.get?, root]
      have same : y = v.at? (i :: l) := StorePut.ownedInj (hy.symm.trans here)
      rw [same] at set
      have eq := setAt_back _ _ _ set
      subst eq
      exact after.trans root.symm
  · exact StorePut.putOther (q := ⟨q, []⟩) put h

/-- What a map's entry holds is a value of an entry. -/
private theorem entryPacks {s : Store} {p : Place} {v : Owned} (h : s.get? p = some (.owned v))
    (entry : s.selectsEntry p = true) : ∃ e, Sparse.pack (some v) = some e := by
  obtain ⟨r, path⟩ := p
  rcases rel_nil_or_snoc path with e | ⟨q, i, e⟩
  · subst path
    simp [Store.selectsEntry] at entry
  · subst path
    simp only [Store.selectsEntry, (rel_snoc_last q i).2, Bool.and_eq_true] at entry
    have keyed := entry.2
    obtain ⟨m, parent⟩ : ∃ m, s.get? ⟨r, q⟩ = some (.owned (.keyed m)) := by
      unfold keyedRead at keyed
      split at keyed
      · exact ⟨_, by assumption⟩
      · contradiction
    obtain ⟨w, old, hw⟩ := rel_get?_owned h
    obtain ⟨w', old', hw'⟩ := rel_get?_owned parent
    have eq : w = w' := by
      have both := old.symm.trans old'
      simpa using both
    subst eq
    rw [rel_at?_append, hw', Option.bind_some, at_key] at hw
    exact ⟨m.find? i, by rw [← hw]; exact Sparse.pack_unpack _⟩

/-- What a place that exists holds, a value or none, can be written back. -/
private theorem putsBack {s : Store} {p : Place} (live : s.placeExists p = true)
    (held : s.get? p = none ∨ ∃ v, s.get? p = some (.owned v)) : (s.put p (s.get? p)).isSome = true := by
  rcases held with empty | ⟨v, hv⟩
  · obtain ⟨t, put⟩ := StorePut.putDefined (x := none) live fun w eq => by cases eq
    rw [empty]
    exact Option.isSome_iff_exists.mpr ⟨t, put⟩
  · obtain ⟨t, put⟩ := StorePut.putDefined (x := some v) live fun w eq entry => by
      cases Option.some.inj eq
      exact entryPacks hv entry
    rw [hv]
    exact Option.isSome_iff_exists.mpr ⟨t, put⟩

/-! ## The reduction where no member completed -/

section
variable {P : Type}

private theorem writeBack (m : Machine P) (y : StrandId) (ks : List EvKind) (hold : List ObjId)
    (p : Place) (v : Owned)
    (ok : ({ kind := .write, place := p } : Access).defined m.store hold = true)
    (read : m.store.get? p = some (.owned v)) :
    ∃ n, lifecycleWrite (m.emit y ks) y hold p (.owned v) = .ok n ∧ Same n.store m.store ∧
      n.strands = m.strands ∧ n.members = m.members ∧ n.origins = m.origins := by
  have live : m.store.placeExists p = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  obtain ⟨t, put⟩ := StorePut.putDefined (x := some v) live fun w eq entry => by
    cases Option.some.inj eq
    exact entryPacks read entry
  change m.store.put p (some (.owned v)) = some t at put
  let mid : Machine P := { m.emit y ks with store := t }
  refine ⟨mid.emit y (EvKind.ofWrite { kind := .write, place := p } p (.owned v)), ?_, ?_, ?_, ?_, ?_⟩
  · unfold lifecycleWrite
    simp only [FrameStep.emit_store, ok, put] <;> rfl
  · rw [FrameStep.emit_store]
    exact put_back (by rw [read]; exact put)
  · exact (Machine.emit_strands _ _ _).trans (Machine.emit_strands m y ks)
  · exact (FrameSample.emit_members _ _ _).trans (FrameSample.emit_members m y ks)
  · exact (Machine.emit_origins _ _ _).trans (Machine.emit_origins m y ks)

/-- Reducing the copies of no member succeeds and keeps the store. -/
theorem reduceNone (y : StrandId) (r : StrandReach) (s : Store) (cs : List Cell)
    (held : ∀ cl ∈ cs, ({ kind := .write, place := cl.cell.redirectBy r.redirect } : Access).defined s
        r.writeHolding = true ∧
      ∀ e f, cl.family = .op e f → ∃ v, s.get? (cl.cell.redirectBy r.redirect) = some (.owned v)) :
    ∀ (m : Machine P) (i : Nat), Same m.store s →
      ∃ n, reduceCells m y r [] i cs = .ok n ∧ Same n.store s ∧
        n.strands = m.strands ∧ n.members = m.members ∧ n.origins = m.origins := by
  induction cs with
  | nil => exact fun m _ same => ⟨m, rfl, same, rfl, rfl, rfl⟩
  | cons cl cs ih =>
    intro m i same
    have one : ∃ n, reduceCell m y r [] i cl = .ok n ∧ Same n.store m.store ∧
        n.strands = m.strands ∧ n.members = m.members ∧ n.origins = m.origins := by
      obtain ⟨ok, value⟩ := held cl List.mem_cons_self
      obtain ⟨cell, family⟩ := cl
      cases family with
      | mark c =>
        refine ⟨m.emit y [], rfl, ?_, Machine.emit_strands _ _ _, FrameSample.emit_members _ _ _,
          Machine.emit_origins _ _ _⟩
        rw [FrameStep.emit_store]
        exact .refl _
      | op e f =>
        obtain ⟨v, hv⟩ := value e f rfl
        rw [← same.get] at hv
        rw [← same.defined] at ok
        obtain ⟨n, step, rest⟩ := writeBack m y
          [EvKind.access { kind := .read, place := cell.redirectBy r.redirect }] r.writeHolding
          (cell.redirectBy r.redirect) v ok hv
        refine ⟨n, ?_, rest⟩
        rw [← step]
        simp only [reduceCell]
        rw [hv]
        rfl
    obtain ⟨n, step, keep, strands, members, origins⟩ := one
    obtain ⟨n', steps, keep', strands', members', origins'⟩ :=
      ih (fun c h => held c (List.mem_cons_of_mem _ h)) n (i + 1) (keep.trans same)
    refine ⟨n', ?_, keep', strands'.trans strands, members'.trans members, origins'.trans origins⟩
    rw [reduceCells, step]
    exact steps

/-- Writing back to each of a list of places what it holds keeps the store. -/
private theorem allBack (place : Nat → Cell → Place) (value : Nat → Cell → Option Held) (s : Store) :
    ∀ (xs : List (Nat × Cell)) (t : Store), Same t s →
      (∀ i cl, (i, cl) ∈ xs → value i cl = s.get? (place i cl)) →
      Same (xs.foldl (fun s (i, cl) => (s.put (place i cl) (value i cl)).getD s) t) s
  | [], _, same, _ => same
  | (i, cl) :: xs, t, same, holds => by
    rw [List.foldl_cons]
    refine allBack place value s xs _ ?_ fun j c h => holds j c (List.mem_cons_of_mem _ h)
    change Same ((t.put (place i cl) (value i cl)).getD t) s
    cases put : t.put (place i cl) (value i cl) with
    | none => exact same
    | some u =>
      rw [holds i cl List.mem_cons_self, ← same.get] at put
      exact (put_back put).trans same

private theorem keptRoots (k : Root → Bool) (xs : List (Root × Held)) (r : Root) :
    (xs.filter fun x => k x.1).find? (·.1 == r) = if k r then xs.find? (·.1 == r) else none := by
  split
  · rename_i h
    exact own_find?_filter_of_keeps _ _ (fun x hx => by
      have eq : x.1 = r := beq_iff_eq.mp hx
      show k x.1 = true
      rw [eq]
      exact h) xs
  · rename_i h
    exact own_find?_filter_of_drops _ _ (fun x hx => by
      have eq : x.1 = r := beq_iff_eq.mp hx
      show k x.1 = false
      rw [eq]
      exact Bool.eq_false_iff.mpr h) xs

private theorem column_find (g : StrandId → Option (Strand P))
    (p : Nat → P × List (String × Held) → StrandId)
    (q : Nat → P × List (String × Held) → Strand P) :
    ∀ (es : List (P × List (String × Held))) (d : Nat),
      (∀ j a, es[j]? = some a → g (p (d + j) a) = some (q (d + j) a)) →
      (column p d es).filterMap g = column q d es
  | [], _, _ => rfl
  | a :: es, d, h => by
    have head : g (p d a) = some (q d a) := h 0 a rfl
    simp only [column, List.filterMap_cons, head]
    rw [column_find g p q es (d + 1) fun j b hb => by
      have next := h (j + 1) b (by simpa using hb)
      rw [show d + (j + 1) = d + 1 + j by omega] at next
      exact next]

/-! ## The site -/

/-- The members' strands' ids, in entry order. -/
def born (b : MemberSite P) : List StrandId :=
  column (childId b.frame.origin) (b.before.counts b.frame.origin).started b.entries

/-- The members' strands as the launch starts them. -/
def strands (b : MemberSite P) : List (Strand P) :=
  column (childStrand b.starter.id b.frame.origin b.cells b.starter.reach)
    (b.before.counts b.frame.origin).started b.entries

/-- What cell number `i` holds after the site's row. -/
def content (b : MemberSite P) (i : Nat) : Option Held :=
  (b.cells[i]?).bind fun cl => b.store.get? (b.starter.reached cl.cell)

/-- The launch with the first member's copies holding what the cells hold. -/
def variedStart (b : MemberSite P) : Machine P :=
  { b.start with
    store := Segments.copyStore b.start.store ((born b).headD []) (content b) b.cells.length }

/-- The site right after its launch. -/
def newSite (b : MemberSite P) : LevelSite P :=
  { site := b, ids := born b, actual := b.start, varied := variedStart b }

/-- The starter waiting for its members. -/
def waiting (b : MemberSite P) : Strand P :=
  { tick b.starter with mode := .joining (born b) b.cells b.next }

/-- What `r`, the launched machine with the site put back, and `q`, the
launch in order from the same machine, share. The members' strands are still
at `r`, where they stay until every site is put back. -/
structure Lowered (b : MemberSite P) (r q : Machine P) : Prop where
  store : SameStore r.store q.store
  acts : ∀ a, a ∈ r.store.acts ↔ a ∈ q.store.acts
  counts : ∀ o, r.counts o = q.counts o
  starter : r.strand? b.starter.id = q.strand? b.starter.id
  above : ∀ s, s ≠ b.starter.id → r.strand? s = b.start.strand? s
  below : ∀ s, s ≠ b.starter.id → q.strand? s = b.before.strand? s
  taken : ∀ z k, (z, k) ∈ r.members ↔ (z, k) ∈ b.before.members ∨ b.Starts z k
  members : ∀ z k, (z, k) ∈ q.members ↔ (z, k) ∈ b.before.members ∨
    ∃ l, b.Starts z l ∧ k = { l with taken := false }

private theorem findOther (xs : List (Strand P)) (p : Strand P) {s : StrandId} (ne : s ≠ p.id) :
    (xs.map fun x => if x.id == p.id then p else x).find? (·.id == s) = xs.find? (·.id == s) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.find?_cons]
    by_cases h : x.id = p.id
    · have no : (p.id == s) = false := by simpa using Ne.symm ne
      simp only [h, beq_self_eq_true, ↓reduceIte, no]
      exact ih
    · have no : (x.id == p.id) = false := by simpa using h
      simp only [no, Bool.false_eq_true, ↓reduceIte]
      rw [ih]

private theorem findSame (xs : List (Strand P)) (p : Strand P) {s : StrandId} {t : Strand P}
    (same : p.id = s) (found : xs.find? (·.id == s) = some t) :
    (xs.map fun x => if x.id == p.id then p else x).find? (·.id == s) = some p := by
  subst same
  induction xs with
  | nil => cases found
  | cons x xs ih =>
    by_cases h : x.id = p.id
    · simp [h]
    · have no : (x.id == p.id) = false := by simpa using h
      simp only [List.map_cons, List.find?_cons, no, Bool.false_eq_true, ↓reduceIte] at found ⊢
      exact ih found

private theorem gotoFrames {st : Strand P} {f : Frame P} {fs : List (Frame P)}
    (h : st.frames = f :: fs) (next : P) :
    st.goto next = { st with frames := { f with point := next } :: fs } := by
  unfold Strand.goto
  rw [h]

private theorem writeKept {s t : Store} {p : Place} (e : s.placeExists p = t.placeExists p)
    (hold : List ObjId) : ({ kind := .write, place := p } : Access).defined s hold =
      ({ kind := .write, place := p } : Access).defined t hold := by
  simp [Access.defined, e]

private theorem recordsMem {o z : StrandId} {site d len : Nat} {t : Bool} {k : MemberKey} :
    (z, k) ∈ records o site t d 0 len ↔ ∃ j, j < len ∧ z = o ++ [d + j] ∧ k = ⟨o, site, j, t⟩ := by
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨j, hj⟩
    have lt := (List.getElem?_eq_some_iff.mp hj).1
    rw [recordSize] at lt
    rw [recordAt _ _ _ _ _ _ j lt, Nat.zero_add] at hj
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hj)
    exact ⟨j, lt, rfl, rfl⟩
  · rintro ⟨j, lt, rfl, rfl⟩
    exact ⟨j, by rw [recordAt _ _ _ _ _ _ j lt, Nat.zero_add]⟩

end

section
variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q}
  {den : Denotes Q} {T : Place → Owned → Prop} {b : MemberSite P} {m : Machine P}
  {fs : List (Frame P)} {evs : List RowEvent}

/-- The site's row, as the starter ran it. -/
theorem launchRow (occ : b.Occurs c env m) : ∃ fs evs, b.starter.frames = b.frame :: fs ∧
    Running c env b.before b.starter b.frame fs b.store evs (.overlap b.entries b.cells b.next) := by
  obtain ⟨_, lookup, mode, empty, ⟨fs, frames⟩, ⟨evs, row⟩, _, step, _⟩ := occ
  obtain ⟨_, _, raw⟩ := stepBy_next step
  obtain ⟨live, ⟨x, hx, active⟩, room⟩ := stepStrand_next_shape raw
  obtain rfl : x = b.starter := Option.some.inj (hx.symm.trans lookup)
  exact ⟨fs, evs, frames, live, lookup, active, room, empty, mode, frames, row⟩

/-- A launch: the site, that its row ran, and what the taken choice leaves. -/
structure Began (c : C) (env : Env) (b : MemberSite P) (fs : List (Frame P)) (evs : List RowEvent) :
    Prop where
  occurs : b.Occurs c env b.start
  row : Running c env b.before b.starter b.frame fs b.store evs (.overlap b.entries b.cells b.next)
  left : Launched b.before b.start b.starter b.frame.origin true b.entries (copies b.cells) b.store evs
    (waiting b) (strands b)
  valid : Valid b.before
  /-- A member before the launch has a strand its origin had started. -/
  fresh : ∀ j z k, (z, k) ∈ b.before.members →
    z ≠ b.frame.origin ++ [(b.before.counts b.frame.origin).started + j]

/-- The launch of a site, from the premises of the executions of `env`. -/
theorem began (faithful : ChoiceFaithful (P := P) c env J T) (occ : b.Occurs c env m) :
    ∃ fs evs, Began c env b fs evs := by
  obtain ⟨fs, evs, _, row⟩ := launchRow occ
  obtain ⟨reach, a2, a3, a4, a5, a6, choice, step, _⟩ := occ
  obtain ⟨⟨V, den, facts⟩, _⟩ := faithful env b.before (.refl env) reach
  have steps := ChildRun.preserves facts row.live
  have state := steps.state ⟨reach, .refl _⟩
  refine ⟨fs, evs, ⟨reach, a2, a3, a4, a5, a6, choice, step, .refl _⟩, row,
    takenExact row choice step, reachedValid reach, ?_⟩
  rintro j z k mem rfl
  have lt := state.records _ k mem b.frame.origin _ (List.prefix_refl _)
  omega

theorem Began.starterAt (w : Began c env b fs evs) :
    b.start.strand? b.starter.id = some (waiting b) :=
  w.left.parentAt (List.mem_of_find?_eq_some w.row.lookup) rfl

theorem Began.childAt (w : Began c env b fs evs) {j : Nat} {a : P × List (String × Held)}
    (ha : b.entries[j]? = some a) :
    b.start.strand? (b.frame.origin ++ [(b.before.counts b.frame.origin).started + j]) =
      some (childStrand b.starter.id b.frame.origin b.cells b.starter.reach
        ((b.before.counts b.frame.origin).started + j) a) :=
  w.left.childAt w.valid (w.valid.strands _ (List.mem_of_find?_eq_some w.row.lookup)).1 ha

/-- Every member's strand has just begun, so the first takes the steps. -/
theorem Began.split (w : Began c env b fs evs) : (newSite b).split b.start = ([], strands b) := by
  unfold LevelSite.split
  have found : (newSite b).ids.filterMap b.start.strand? = strands b :=
    column_find b.start.strand? (childId b.frame.origin)
      (childStrand b.starter.id b.frame.origin b.cells b.starter.reach) b.entries _
      fun _ _ ha => w.childAt ha
  rw [found]
  unfold strands
  cases b.entries <;> rfl

theorem Began.members (w : Began c env b fs evs) {z : StrandId} {k : MemberKey} :
    (z, k) ∈ b.start.members ↔ (z, k) ∈ b.before.members ∨ ∃ j, j < b.entries.length ∧
      z = b.frame.origin ++ [(b.before.counts b.frame.origin).started + j] ∧
      k = ⟨b.frame.origin, (b.before.counts b.frame.origin).sites, j, true⟩ := by
  obtain ⟨_, batch, _, members, _⟩ := w.left.batch
  rw [members, batch.members, List.mem_append, recordsMem]
  have base : (prepare b.before b.starter.id b.frame.origin b.store evs).members = b.before.members :=
    FrameSample.afterRow_members _ _ _ _
  have count : ((prepare b.before b.starter.id b.frame.origin b.store evs).counts
      b.frame.origin).started = (b.before.counts b.frame.origin).started := by
    rw [Launch.preparedCount]
  rw [base, count]

/-- The members the site starts are the new keys. -/
theorem Began.starts (w : Began c env b fs evs) {z : StrandId} {k : MemberKey} :
    b.Starts z k ↔ ∃ j, j < b.entries.length ∧
      z = b.frame.origin ++ [(b.before.counts b.frame.origin).started + j] ∧
      k = ⟨b.frame.origin, (b.before.counts b.frame.origin).sites, j, true⟩ := by
  constructor
  · rintro ⟨_, _, _, _, _, absent, present⟩
    exact (w.members.mp present).resolve_left absent
  · rintro ⟨j, lt, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, lt, rfl, fun old => w.fresh j _ _ old rfl,
      w.members.mpr (.inr ⟨j, lt, rfl, rfl⟩)⟩

theorem bornMem {z : StrandId} : z ∈ born b ↔ ∃ j, j < b.entries.length ∧
    z = b.frame.origin ++ [(b.before.counts b.frame.origin).started + j] := by
  constructor
  · intro h
    obtain ⟨j, a, ha, eq⟩ := columnMem h
    exact ⟨j, (List.getElem?_eq_some_iff.mp ha).1, eq⟩
  · rintro ⟨j, lt, rfl⟩
    exact List.mem_iff_getElem?.mpr ⟨j, columnAt (childId b.frame.origin) _
      (List.getElem?_eq_getElem lt)⟩

/-- No strand has a new member's id before the launch. -/
theorem Began.absent (w : Began c env b fs evs) (j : Nat) :
    b.before.strand? (b.frame.origin ++ [(b.before.counts b.frame.origin).started + j]) = none := by
  apply List.find?_eq_none.mpr
  intro x hx found
  have id : x.id = b.frame.origin ++ [(b.before.counts b.frame.origin).started + j] := beq_iff_eq.mp found
  have used := (w.valid.strands x hx).1
  rw [id] at used
  exact Launch.Used.fresh (Nat.le_add_right _ j) used

/-- A strand that is neither the starter nor a new member has its record as
before the launch. -/
theorem Began.other (w : Began c env b fs evs) {s : StrandId} (ne : s ≠ b.starter.id)
    (old : ∀ z ∈ born b, s ≠ z) : b.start.strand? s = b.before.strand? s := by
  have none : (strands b).find? (·.id == s) = none := by
    apply List.find?_eq_none.mpr
    intro x hx found
    obtain ⟨j, a, ha, rfl⟩ := columnMem hx
    exact old _ (bornMem.mpr ⟨j, (List.getElem?_eq_some_iff.mp ha).1, rfl⟩) (beq_iff_eq.mp found).symm
  unfold Machine.strand?
  rw [w.left.strands]
  refine (findOther _ (waiting b) ne).trans ?_
  rw [List.find?_append, none, Option.or_none]

/-- A strand after the launch is the waiting starter, one from before it or a
new member's. -/
theorem Began.strandOf (w : Began c env b fs evs) {st : Strand P} (mem : st ∈ b.start.strands) :
    st = waiting b ∨ st ∈ b.before.strands ∨ st ∈ strands b := by
  rw [w.left.strands] at mem
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
  split
  · exact .inl rfl
  · exact .inr (List.mem_append.mp hx)

/-! ## What the cells hold -/

/-- Each cell as the launch needs it: the starter may write it, and what it
holds is what a member's copy may start from. -/
private def CellHeld (T : Place → Owned → Prop) (b : MemberSite P) (cl : Cell) : Prop :=
  ({ kind := .write, place := b.starter.reached cl.cell } : Access).defined b.store
      b.starter.writes = true ∧
    (∀ e f, cl.family = .op e f → ∃ v, b.store.get? (b.starter.reached cl.cell) = some (.owned v)) ∧
    cl.family.Starts (T cl.cell) (b.store.get? (b.starter.reached cl.cell)) ∧
    (b.store.get? (b.starter.reached cl.cell) = none ∨
      ∃ v, b.store.get? (b.starter.reached cl.cell) = some (.owned v) ∧ T cl.cell v)

private theorem cellHeld (facts : MemberFacts c env J V den T b.start) (w : Began c env b fs evs)
    {cl : Cell} (mem : cl ∈ b.cells) : CellHeld T b cl := by
  obtain ⟨reach, _, _, _, _, _, _, step, _⟩ := w.occurs
  obtain ⟨targets, _⟩ := facts.sites b w.occurs
  obtain ⟨legal, accesses⟩ := targets.2 cl mem
  obtain ⟨_, holds, _⟩ := facts.lawful b.before b.starter b.frame fs b.store evs b.entries b.cells
    b.next cl ⟨reach, .step _ _ _ (.strand _) step (.refl _)⟩
    (List.mem_of_find?_eq_some w.row.lookup) w.row.mode w.row.empty w.row.frames w.row.row mem
  have ok : ({ kind := .write, place := b.starter.reached cl.cell } : Access).defined b.store
      b.starter.writes = true := by
    have listed : ({ kind := .write, place := b.starter.reached cl.cell } : Access) ∈
        cl.reductionAccesses b.starter.reach := by
      cases hf : cl.family <;> simp [Cell.reductionAccesses, hf, Strand.reached]
    exact (accesses _ listed).2.1
  refine ⟨ok, ?_⟩
  cases hf : cl.family with
  | op e f =>
    rw [hf] at holds
    cases hv : b.store.get? (b.starter.reached cl.cell) with
    | none => rw [hv] at holds; exact holds.elim
    | some h =>
      cases h with
      | owned v =>
        rw [hv] at holds
        exact ⟨fun _ _ _ => ⟨v, rfl⟩, holds, .inr ⟨v, rfl, holds⟩⟩
      | _ => rw [hv] at holds; exact holds.elim
  | mark v =>
    rw [hf] at legal
    exact ⟨(by intro _ _ h; cases h), trivial, (show _ ∧ _ from legal).2⟩

theorem Began.installed (w : Began c env b fs evs) :
    Installed b.before b.start b.frame.origin true b.entries (copies b.cells) b.store := by
  obtain ⟨_, _, _, _, _, _, choice, step, _⟩ := w.occurs
  exact (takenLaunch w.valid w.row choice step w.starterAt rfl).1

/-- A place whose root exists after the row holds the same after the
launch. -/
private theorem keptGet (w : Began c env b fs evs) {p : Place} (live : b.store.rootExists p.root = true) :
    b.start.store.get? p = b.store.get? p :=
  ((w.installed.agrees p fun j _ name =>
    w.row.apart w.valid live (Nat.le_add_right _ j) name).2 p (ov_covers_refl p)).symm

private theorem keptExists (w : Began c env b fs evs) {p : Place}
    (live : b.store.rootExists p.root = true) :
    b.start.store.placeExists p = b.store.placeExists p :=
  (w.installed.agrees p fun j _ name =>
    w.row.apart w.valid live (Nat.le_add_right _ j) name).1.symm

/-- The reduction at the launch, which no member's copy enters. -/
theorem Began.reduced (facts : MemberFacts c env J V den T b.start) (w : Began c env b fs evs) :
    ∃ r, (newSite b).reduced b.start = some r ∧ Same r.store b.start.store ∧
      r.strands = b.start.strands ∧ r.members = b.start.members ∧ r.origins = b.start.origins := by
  have held : ∀ cl ∈ b.cells,
      ({ kind := .write, place := cl.cell.redirectBy b.starter.reach.redirect } : Access).defined
        b.start.store b.starter.reach.writeHolding = true ∧
      ∀ e f, cl.family = .op e f →
        ∃ v, b.start.store.get? (cl.cell.redirectBy b.starter.reach.redirect) = some (.owned v) := by
    intro cl mem
    obtain ⟨ok, value, _⟩ := cellHeld facts w mem
    have live := FrameStep.defined_root ok
    constructor
    · exact (writeKept (keptExists w live) _).trans ok
    · intro e f hf
      obtain ⟨v, hv⟩ := value e f hf
      exact ⟨v, (keptGet w live).trans hv⟩
  obtain ⟨r, steps, same, strands, members, origins⟩ :=
    reduceNone b.starter.id b.starter.reach b.start.store b.cells held b.start 0 (.refl _)
  refine ⟨r.dropActivations [], ?_, same, strands, members, origins⟩
  unfold LevelSite.reduced
  rw [show b.start.strand? (newSite b).site.starter.id = some (waiting b) from w.starterAt, w.split]
  change (match reduceCells b.start b.starter.id b.starter.reach [] 0 b.cells with
    | .ok r => some (r.dropActivations [])
    | .error _ => none) = _
  simp only [steps]

/-! ## The site is open -/

private theorem firstBorn {z : Strand P} {later : List (Strand P)} (h : strands b = z :: later) :
    (born b).headD [] = z.id ∧ z.id ∈ born b := by
  unfold strands at h
  unfold born
  cases es : b.entries with
  | nil =>
    rw [es, column] at h
    cases h
  | cons a es' =>
    rw [es, column] at h
    obtain ⟨rfl, _⟩ := List.cons.inj h
    refine ⟨rfl, ?_⟩
    rw [column]
    exact List.mem_cons_self

/-- The first member's copies hold what the cells hold. -/
private theorem variedCopy {z : StrandId} (head : (born b).headD [] = z) {i : Nat} {cl : Cell}
    (hi : b.cells[i]? = some cl) :
    (variedStart b).store.get? (copyPlace (z, 0) i) = b.store.get? (b.starter.reached cl.cell) := by
  change (Segments.copyStore _ _ _ _).get? _ = _
  rw [head, Segments.copyStore_get_copy (List.getElem?_eq_some_iff.mp hi).1]
  simp only [content, hi, Option.bind_some]

/-- The site just launched is open: its first member stands at its launch. -/
theorem newSite_open (facts : MemberFacts c env J V den T b.start) (w : Began c env b fs evs) :
    (newSite b).Open c env T b.start := by
  have listed : ∀ x ∈ strands b, b.start.strand? x.id = some x := by
    intro x hx
    obtain ⟨j, a, ha, rfl⟩ := columnMem hx
    exact w.childAt ha
  refine ⟨w.occurs, ⟨waiting b, w.starterAt, w.row.empty, rfl, rfl⟩, ?_, ⟨columnSize _ _ _, ?_⟩, ?_⟩
  · intro z
    change z ∈ born b ↔ _
    rw [bornMem]
    constructor
    · rintro ⟨j, lt, eq⟩
      exact ⟨_, w.starts.mpr ⟨j, lt, eq, rfl⟩⟩
    · rintro ⟨k, h⟩
      obtain ⟨j, lt, eq, _⟩ := w.starts.mp h
      exact ⟨j, lt, eq⟩
  · intro z hz
    obtain ⟨j, a, ha, rfl⟩ := columnMem hz
    exact ⟨_, w.childAt ha⟩
  · intro z later split
    rw [w.split] at split
    change strands b = z :: later at split
    have here : z ∈ strands b := by rw [split]; exact List.mem_cons_self
    obtain ⟨head, inBorn⟩ := firstBorn split
    refine ⟨fun x hx => listed x (by rw [split]; exact List.mem_cons_of_mem _ hx), ?_, ?_⟩
    · obtain ⟨j, lt, eq⟩ := bornMem.mp inBorn
      have starts := w.starts.mpr ⟨j, lt, eq, rfl⟩
      obtain ⟨reach, _, _, _, _, _, _, step, _⟩ := w.occurs
      obtain ⟨_, _, _, _, _, absent, present⟩ := id starts
      refine ⟨_, starts, ⟨⟨b.before, b.starter.id, reach, step, .refl _, absent, present, rfl⟩,
        .refl _, listed z here, rfl, fun _ _ => rfl, z, listed z here, ?_,
        fun p _ _ => ⟨rfl, fun _ _ => rfl⟩⟩⟩
      obtain ⟨_, _, _, rfl⟩ := columnMem here
      exact ⟨rfl, rfl, rfl, rfl, by simp [childStrand], rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨r, reduced, same, _⟩ := w.reduced facts
      refine ⟨(variedStart b).store, r, ⟨.inr ⟨content b, ?_⟩, ?_⟩, reduced, ?_, .refl _, rfl, rfl, ?_⟩
      · change Segments.copyStore _ ((born b).headD []) _ _ = _
        rw [head]
        rfl
      · intro i cl hi
        obtain ⟨_, _, legal⟩ := cellHeld facts w (List.mem_of_getElem? hi)
        rw [variedCopy head hi]
        exact legal
      · intro i cl hi
        obtain ⟨ok, _⟩ := cellHeld facts w (List.mem_of_getElem? hi)
        rw [variedCopy head hi, same.get]
        exact (keptGet w (FrameStep.defined_root ok)).symm
      · intro i cl hi
        obtain ⟨ok, _, _, held⟩ := cellHeld facts w (List.mem_of_getElem? hi)
        have live := FrameStep.defined_root ok
        have here : r.store.get? (b.starter.reached cl.cell) = b.store.get? (b.starter.reached cl.cell) :=
          (same.get _).trans (keptGet w live)
        change (r.store.put (b.starter.reached cl.cell)
          ((variedStart b).store.get? (copyPlace (z.id, 0) i))).isSome = true
        rw [variedCopy head hi, ← here]
        refine putsBack ?_ ?_
        · rw [same.places, keptExists w live]
          exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
        · rw [here]
          exact held.imp id fun ⟨v, hv, _⟩ => ⟨v, hv⟩

/-! ## The site put back -/

/-- The entries' bindings have program names. -/
private theorem argNames (facts : MemberFacts c env J V den T b.start) (w : Began c env b fs evs)
    {j : Nat} {a : P × List (String × Held)} (ha : b.entries[j]? = some a) :
    ∀ arg ∈ a.2, arg.1.startsWith copyPrefix = false := by
  obtain ⟨reach, _, _, _, _, _, _, step, _⟩ := w.occurs
  have ok := facts.faithful.names b.before b.starter.id ⟨reach, b.start, step, .refl _⟩
    _ _ _ _ _ _ w.row.lookup w.row.mode w.row.empty w.row.frames w.row.row
  have names := own_execRow_finishes _ (JoinWrites.checkedControl _) ok
  have entries : (b.entries.all fun e => e.2.all fun a => !a.1.startsWith copyPrefix) = true :=
    (Bool.and_eq_true_iff.mp names).2
  intro arg mem
  have entry := List.all_eq_true.mp entries a (List.mem_of_getElem? ha)
  have name := List.all_eq_true.mp entry arg mem
  simpa using name

/-- What the launch in order leaves, from the same row. -/
private theorem ordered (w : Began c env b fs evs) {env' : Env} {q : Machine P}
    (choice : env'.overlap b.frame.origin (b.before.counts b.frame.origin).sites = false)
    (step : stepBy c env' b.before b.starter.id = some q) :
    Launched b.before q b.starter b.frame.origin false b.entries [] b.store evs
      { tick b.starter with
        frames := column (childFrame b.frame.origin) (b.before.counts b.frame.origin).started
          b.entries ++ { b.frame with point := b.next } :: fs } [] ∧
    Installed b.before q b.frame.origin false b.entries [] b.store := by
  obtain ⟨_, _, raw⟩ := stepBy_next step
  have room := (stepStrand_next_shape raw).2.2
  have row : Running c env' b.before b.starter b.frame fs b.store evs
      (.overlap b.entries b.cells b.next) :=
    ⟨w.row.live, w.row.lookup, w.row.active, room, w.row.empty, w.row.mode, w.row.frames, w.row.row⟩
  exact ⟨orderedExact row choice step, (orderedLaunch w.valid row choice step).1⟩

/-- The roots that hold a copy of a member of the site. -/
private def isCopy (b : MemberSite P) : Root → Bool
  | .binding (y, 0) name => (born b).contains y && name.startsWith copyPrefix
  | _ => false

private theorem isCopyOff {r : Root} (away : ∀ j, j < b.entries.length → ∀ name,
    r ≠ .binding (b.frame.origin ++ [(b.before.counts b.frame.origin).started + j], 0) name) :
    isCopy b r = false := by
  cases r with
  | binding a name =>
    obtain ⟨y, n⟩ := a
    cases n with
    | zero =>
      change ((born b).contains y && name.startsWith copyPrefix) = false
      cases mem : (born b).contains y with
      | false => rfl
      | true =>
        rw [List.contains_iff_mem] at mem
        obtain ⟨j, lt, eq⟩ := bornMem.mp mem
        exact (away j lt name (by rw [eq])).elim
    | succ n => rfl
  | _ => rfl

/-- The launch in order holds at each root what the taken one holds, but for
the copies. -/
private theorem orderedRoots (facts : MemberFacts c env J V den T b.start) (w : Began c env b fs evs)
    {q : Machine P} (inOrder : Installed b.before q b.frame.origin false b.entries [] b.store)
    (r : Root) : q.store.root? r = if isCopy b r then none else b.start.store.root? r := by
  by_cases new : ∃ j name, j < b.entries.length ∧
      r = .binding (b.frame.origin ++ [(b.before.counts b.frame.origin).started + j], 0) name
  · obtain ⟨j, name, lt, rfl⟩ := new
    have ha := List.getElem?_eq_getElem lt
    have mem : (born b).contains (b.frame.origin ++ [(b.before.counts b.frame.origin).started + j]) =
        true := by
      rw [List.contains_iff_mem]
      exact bornMem.mpr ⟨j, lt, rfl⟩
    have mine := inOrder.argsAll j _ ha name (by simp)
    dsimp only at mine
    rw [mine]
    cases reserved : name.startsWith copyPrefix with
    | true =>
      simp only [isCopy, mem, reserved, Bool.and_self, ↓reduceIte]
      refine (bindAbsent _ _ _ _ fun arg harg eq => ?_).trans rfl
      have plain := argNames facts w ha arg harg
      rw [eq, reserved] at plain
      cases plain
    | false =>
      simp only [isCopy, reserved, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      have theirs := w.installed.argsAll j _ ha name fun arg harg eq => by
        have mark := copyNames b.cells arg harg
        rw [eq, reserved] at mark
        cases mark
      dsimp only at theirs
      exact theirs.symm
  · have away : ∀ j, j < b.entries.length → ∀ name,
        r ≠ .binding (b.frame.origin ++ [(b.before.counts b.frame.origin).started + j], 0) name :=
      fun j lt name eq => new ⟨j, name, lt, eq⟩
    rw [isCopyOff away]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have one := (inOrder.agrees ⟨r, []⟩ away).2 ⟨r, []⟩ (ov_covers_refl _)
    have two := (w.installed.agrees ⟨r, []⟩ away).2 ⟨r, []⟩ (ov_covers_refl _)
    exact one.symm.trans two

/-- The store with the first member in place: the copies are gone and
everything else is as the launch left it. -/
private theorem inPlaceRoots (facts : MemberFacts c env J V den T b.start) (w : Began c env b fs evs)
    {z : Strand P} {later : List (Strand P)} (split : strands b = z :: later) {s : Store}
    (same : Same s b.start.store) :
    (∀ r, ((newSite b).inPlace z s).root? r =
      if isCopy b r then none else b.start.store.root? r) ∧
    ((newSite b).inPlace z s).acts = b.start.store.acts := by
  obtain ⟨head, inBorn⟩ := firstBorn split
  let own : Root → Bool
    | .binding a _ => z.activations.contains a
    | _ => false
  let back : Store := ((List.range b.cells.length).zip b.cells).foldl (fun s (i, cl) =>
    (s.put (b.starter.reached cl.cell) ((variedStart b).store.get? (copyPlace (z.id, 0) i))).getD s) s
  have kept : Same back b.start.store := by
    refine allBack (fun _ cl => b.starter.reached cl.cell)
      (fun i _ => (variedStart b).store.get? (copyPlace (z.id, 0) i)) b.start.store _ s same ?_
    intro i cl mem
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨hr, hc⟩ := List.getElem?_zip_eq_some.mp hk
    obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp hr
    rw [List.getElem_range] at eq
    subst eq
    obtain ⟨ok, _⟩ := cellHeld facts w (List.mem_of_getElem? hc)
    exact (variedCopy head hc).trans (keptGet w (FrameStep.defined_root ok)).symm
  have form : (newSite b).inPlace z s = { back with
    roots := back.roots.filter (fun x => !isCopy b x.1 && !own x.1) ++
        (variedStart b).store.roots.filter fun x => own x.1 && !isCopy b x.1 } := by
    unfold LevelSite.inPlace
    rfl
  rw [form]
  refine ⟨?_, kept.2⟩
  intro r
  change (List.find? _ (_ ++ _)).map Prod.snd = _
  rw [List.find?_append, keptRoots (fun r => !isCopy b r && !own r),
    keptRoots (fun r => own r && !isCopy b r)]
  cases copy : isCopy b r with
  | true => simp
  | false =>
    cases mine : own r with
    | false =>
      simp only [Bool.not_false, Bool.and_self, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        Option.or_none]
      exact kept.1 r
    | true =>
      simp only [Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
        ↓reduceIte, Option.none_or]
      change (Segments.copyStore b.start.store ((born b).headD []) (content b) b.cells.length).root? r = _
      rw [head]
      apply Segments.copyStore_root_other
      rintro i _ rfl
      have yes : isCopy b (copyPlace (z.id, 0) i).root = true := by
        have name := Segments.copyStarts i
        have mem : (born b).contains z.id = true := by rwa [List.contains_iff_mem]
        change ((born b).contains z.id && (copyName i).startsWith copyPrefix) = true
        rw [mem, name]
        rfl
      rw [yes] at copy
      cases copy

private theorem stackFrames (s o : StrandId) (cells : List Cell) (r : StrandReach) :
    ∀ (es : List (P × List (String × Held))) (d : Nat),
      (column (childStrand s o cells r) d es).flatMap (·.frames) = column (childFrame o) d es
  | [], _ => rfl
  | a :: es, d => by
    show _ = childFrame o d a :: column (childFrame o) (d + 1) es
    rw [← stackFrames s o cells r es (d + 1)]
    rfl

/-- Putting the site back right after its launch gives what the launch in
order leaves, whatever environment that takes the site in order. -/
theorem newSite_lower (facts : MemberFacts c env J V den T b.start) (w : Began c env b fs evs)
    {env' : Env} {q : Machine P}
    (choice : env'.overlap b.frame.origin (b.before.counts b.frame.origin).sites = false)
    (step : stepBy c env' b.before b.starter.id = some q) :
    ∃ r, (newSite b).lower b.start = some r ∧ Lowered b r q := by
  obtain ⟨inOrder, installed⟩ := ordered w choice step
  obtain ⟨r, reduced, same, keepStrands, keepMembers, keepOrigins⟩ := w.reduced facts
  have present : b.starter ∈ b.before.strands := List.mem_of_find?_eq_some w.row.lookup
  let parent : Strand P := { tick b.starter with
    frames := column (childFrame b.frame.origin) (b.before.counts b.frame.origin).started
      b.entries ++ { b.frame with point := b.next } :: fs }
  have starterQ : q.strand? b.starter.id = some parent := inOrder.parentAt present rfl
  -- The machine put back has the store of the launch without its copies.
  have shape : ∃ v : Store, (newSite b).lower b.start =
        some (({ r with store := v } : Machine P).setStrand parent) ∧
      (∀ x, v.root? x = if isCopy b x then none else b.start.store.root? x) ∧
      v.acts = b.start.store.acts := by
    have after : Strand.goto { waiting b with mode := .run } b.next =
        { tick b.starter with frames := { b.frame with point := b.next } :: fs } := by
      refine (gotoFrames (st := { waiting b with mode := .run }) w.row.frames b.next).trans ?_
      exact congrArg (fun mode => ({ tick b.starter with
        mode, frames := { b.frame with point := b.next } :: fs } : Strand P)) w.row.mode.symm
    unfold LevelSite.lower
    rw [show b.start.strand? (newSite b).site.starter.id = some (waiting b) from w.starterAt, reduced,
      w.split]
    cases split : strands b with
    | nil =>
      have empty : b.entries = [] := by
        have size : (strands b).length = b.entries.length := columnSize _ _ _
        rw [split] at size
        exact List.length_eq_zero_iff.mp size.symm
      refine ⟨r.store, ?_, ?_, same.2⟩
      · change some (r.setStrand (Strand.goto { waiting b with mode := .run } b.next)) = _
        have alone : parent =
            { tick b.starter with frames := { b.frame with point := b.next } :: fs } := by
          simp only [parent, empty, column, List.nil_append]
        exact congrArg (fun p => some (r.setStrand p)) (after.trans alone.symm)
      · intro x
        rw [same.1 x]
        rw [isCopyOff fun j lt => by rw [empty] at lt; exact (Nat.not_lt_zero _ lt).elim]
        rfl
    | cons z later =>
      obtain ⟨roots, acts⟩ := inPlaceRoots facts w split same
      refine ⟨(newSite b).inPlace z r.store, ?_, roots, acts⟩
      have record : z.mode = .run ∧ z.pending = [] ∧ z.holding = [] := by
        have here : z ∈ strands b := by rw [split]; exact List.mem_cons_self
        obtain ⟨_, _, _, rfl⟩ := columnMem here
        exact ⟨rfl, rfl, rfl⟩
      obtain ⟨mode, pending, holding⟩ := record
      have stack : z.frames ++ later.flatMap (·.frames) =
          column (childFrame b.frame.origin) (b.before.counts b.frame.origin).started b.entries := by
        rw [← stackFrames b.starter.id b.frame.origin b.cells b.starter.reach]
        change _ = (strands b).flatMap (·.frames)
        rw [split, List.flatMap_cons]
      have run : (Mode.run : Mode P) = b.starter.mode := w.row.mode.symm
      have owes : ([] : List Pending) = b.starter.pending := w.row.empty.symm
      have record : ({ Strand.goto { waiting b with mode := .run } b.next with
          frames := z.frames ++ later.flatMap (·.frames) ++
            (Strand.goto { waiting b with mode := .run } b.next).frames
          mode := z.mode
          pending := z.pending.map (Pending.onStack b z.id)
          holding := if z.holding.isEmpty then (waiting b).holding else z.holding
          readOnly := if z.holding.isEmpty then (waiting b).readOnly else z.readOnly } : Strand P) =
          parent := by
        rw [after, mode, pending, holding, stack]
        simp only [List.map_nil, List.isEmpty_nil, ↓reduceIte]
        rw [run, owes]
        rfl
      exact congrArg (fun p => some (({ r with store := (newSite b).inPlace z r.store } :
        Machine P).setStrand p)) record
  obtain ⟨v, lower, roots, acts⟩ := shape
  have strandsR : (({ r with store := v } : Machine P).setStrand parent).strands =
      b.start.strands.map fun x => if x.id == parent.id then parent else x := by
    change r.strands.map _ = _
    rw [keepStrands]
  obtain ⟨u, batch, counts, _, store⟩ := w.left.batch
  obtain ⟨u', batch', counts', members', store'⟩ := inOrder.batch
  refine ⟨_, lower, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x
    exact (roots x).trans (orderedRoots facts w installed x).symm
  · intro a
    change a ∈ v.acts ↔ _
    rw [acts, store, store', batch.acts, batch'.acts]
  · intro o
    have mine : (({ r with store := v } : Machine P).setStrand parent).counts o = b.start.counts o := by
      simp only [Machine.counts, Machine.setStrand, keepOrigins]
    rw [mine, w.installed.counts, installed.counts]
  · rw [starterQ]
    have found : b.start.strand? b.starter.id = some (waiting b) := w.starterAt
    unfold Machine.strand? at found ⊢
    rw [strandsR]
    exact findSame _ parent rfl found
  · intro s ne
    unfold Machine.strand?
    rw [strandsR]
    exact findOther _ parent ne
  · intro s ne
    unfold Machine.strand?
    rw [inOrder.strands, List.append_nil]
    exact findOther _ parent ne
  · intro z k
    change (z, k) ∈ r.members ↔ _
    rw [keepMembers, w.members, w.starts]
  · intro z k
    have base : (prepare b.before b.starter.id b.frame.origin b.store evs).members =
        b.before.members := FrameSample.afterRow_members _ _ _ _
    have count : ((prepare b.before b.starter.id b.frame.origin b.store evs).counts
        b.frame.origin).started = (b.before.counts b.frame.origin).started := by
      rw [Launch.preparedCount]
    rw [members', batch'.members, List.mem_append, recordsMem, base, count]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨j, lt, rfl, rfl⟩
      exact ⟨_, w.starts.mpr ⟨j, lt, rfl, rfl⟩, rfl⟩
    · rintro ⟨l, h, rfl⟩
      obtain ⟨j, lt, rfl, rfl⟩ := w.starts.mp h
      exact ⟨j, lt, rfl, rfl⟩

end

end LaunchSite
end Kernel
