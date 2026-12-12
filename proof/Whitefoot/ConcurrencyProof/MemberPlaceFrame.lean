import Whitefoot.ConcurrencyLemmas
import Whitefoot.OwnProofs.RowNext
import Whitefoot.OwnProofs.Overlap
import Whitefoot.OpProof.WindowFacts

/-! # Existence and subtree lookup outside a step's footprint (#1118)

An access records a write or consumption. Binding arguments and removing
bindings instead change the set of activations. We follow the events and
the live roots through the intermediate stores of one successful step.
-/

namespace Kernel
namespace PlaceFrame

/-- Preserve occupancy and the number of children, including at an ancestor
whose contents change. -/
def shape (v : Option Held) : Option Nat :=
  v.map fun h => match h with
  | .owned (.agg _ _ ps) => ps.length
  | _ => 0

theorem width {ps ps' : Parts} {i : Nat} {x : Option Owned}
    (put : ps.set? i x = some ps') : ps'.length = ps.length := by
  induction i generalizing ps ps' with
  | zero =>
    cases ps <;> cases x <;> simp [Parts.set?] at put <;> subst ps' <;> rfl
  | succ i ih =>
    cases ps with
    | nil => simp [Parts.set?] at put
    | vacant r =>
      obtain ⟨q, h, rfl⟩ := WinFacts.map_some
        (show (r.set? i x).map Parts.vacant = some ps' from put)
      exact congrArg Nat.succ (ih h)
    | full v r =>
      obtain ⟨q, h, rfl⟩ := WinFacts.map_some
        (show (r.set? i x).map (Parts.full v) = some ps' from put)
      exact congrArg Nat.succ (ih h)

/-- At a proper ancestor the shape suffices. On a separate branch the
entire value is unchanged. -/
def Kept (p q : Path) (x y : Option Held) : Prop :=
  shape y = shape x ∧ (¬ q <+: p → y = x)

def atPath (v : Owned) (q : Path) := (v.at? q).map Held.owned

theorem set_part {ps ps' : Parts} {i : Nat} {x : Option Owned} {heap : Bool} {tag : Nat}
    {p q : Path} (put : ps.set? i x = some ps')
    (same : ∀ t, q = i :: t →
      ∃ a b, ps.get? i = some (some a) ∧ x = some b ∧ Kept p t (atPath a t) (atPath b t)) :
    Kept (i :: p) q (atPath (.agg heap tag ps) q) (atPath (.agg heap tag ps') q) := by
  cases q with
  | nil => exact ⟨by simp [atPath, Owned.at?, shape, width put],
      fun h => (h ⟨_, rfl⟩).elim⟩
  | cons j t =>
    by_cases h : j = i
    · subst j
      obtain ⟨a, b, ha, rfl, hab⟩ := same t rfl
      simp only [atPath, Owned.at?, WinFacts.get?_set?_self _ _ _ _ put, ha]
      refine ⟨hab.1, fun h => hab.2 ?_⟩
      rintro ⟨u, hu⟩
      exact h ⟨u, congrArg (List.cons i) hu⟩
    · simp only [atPath, Owned.at?, WinFacts.get?_set?_ne _ _ _ _ _ put h]
      exact ⟨rfl, fun _ => rfl⟩

theorem set_shape {v v' : Owned} {w : Option Owned} {p q : Path}
    (put : v.setAt p w = some v') (away : ¬ p <+: q) : Kept p q (atPath v q) (atPath v' q) := by
  induction p generalizing v v' q with
  | nil => exact (away ⟨q, rfl⟩).elim
  | cons i t ih =>
    cases t with
    | nil =>
      cases v <;> simp only [Owned.setAt] at put <;> try contradiction
      obtain ⟨_, hp, rfl⟩ := WinFacts.map_some put
      exact set_part hp (fun t he => (away ⟨t, he.symm⟩).elim)
    | cons j r =>
      cases v <;> simp only [Owned.setAt] at put <;> try contradiction
      split at put <;> try contradiction
      rename_i a ha
      split at put <;> try contradiction
      rename_i b hb
      obtain ⟨_, hp, rfl⟩ := WinFacts.map_some put
      apply set_part hp
      intro t ht
      refine ⟨a, b, ha, rfl, ih hb ?_⟩
      rintro ⟨s, hs⟩
      exact away ⟨s, (congrArg (List.cons i) hs).trans ht.symm⟩

theorem put_shape {s s' : Store} {p q : Place} {w : Option Held}
    (put : s.put p w = some s') (away : p.covers q ≠ true) :
    s'.acts = s.acts ∧ (shape (s'.get? q) = shape (s.get? q) ∧ (q.covers p ≠ true → s'.get? q = s.get? q)) := by
  obtain ⟨r, t⟩ := p
  obtain ⟨u, l⟩ := q
  cases t with
  | nil =>
    have ne : u ≠ r := fun h => away (ov_covers_iff.mpr ⟨h, ⟨l, rfl⟩⟩)
    rw [Store.put_root] at put
    cases put
    rw [Store.get?_setRoot_other s w (p := ⟨u, l⟩) ne]
    exact ⟨by cases w <;> rfl, rfl, fun _ => rfl⟩
  | cons i t =>
    suffices h : ∀ v v' x, s.root? r = some (.owned v) → v.setAt (i :: t) x = some v' →
        s' = s.setRoot r (some (.owned v')) →
        s'.acts = s.acts ∧ (shape (s'.get? ⟨u, l⟩) = shape (s.get? ⟨u, l⟩) ∧
          ((Place.mk u l).covers ⟨r, i :: t⟩ ≠ true → s'.get? ⟨u, l⟩ = s.get? ⟨u, l⟩)) by
      simp only [Store.put] at put
      split at put <;> try contradiction
      all_goals
        obtain ⟨_, hs, he⟩ := WinFacts.map_some put
        exact h _ _ _ (by assumption) hs he.symm
    rintro v v' x hv hs rfl
    refine ⟨rfl, ?_⟩
    by_cases he : u = r
    · subst u
      have h := set_shape (q := l) hs (fun hp => away (ov_covers_iff.mpr ⟨rfl, hp⟩))
      have k : Kept (i :: t) l (s.get? ⟨r, l⟩)
          ((s.setRoot r (some (.owned v'))).get? ⟨r, l⟩) := by
        cases l <;> simpa only [Store.get?, Store.root?_setRoot_self, hv, atPath, Owned.at?,
          Option.map_some] using h
      exact ⟨k.1, fun hn => k.2 (fun hl => hn (ov_covers_iff.mpr ⟨rfl, hl⟩))⟩
    · rw [Store.get?_setRoot_other _ _ (p := ⟨u, l⟩) he]
      exact ⟨rfl, fun _ => rfl⟩

/-- Even an empty slot stays addressable. -/
theorem put_exists {s s' : Store} {p q : Place} {w : Option Held}
    (put : s.put p w = some s') (away : p.covers q ≠ true) :
    s'.placeExists q = s.placeExists q := by
  have root : s'.rootExists q.root = s.rootExists q.root := by
    cases q.root <;> simp [Store.rootExists, (put_shape put away).1]
  have kept : ∀ l, l <+: q.path →
      shape (s'.get? ⟨q.root, l⟩) = shape (s.get? ⟨q.root, l⟩) := by
    intro l hl
    exact (put_shape (q := ⟨q.root, l⟩) put
      (fun h => away (ov_covers_trans h (ov_covers_iff.mpr ⟨rfl, hl⟩)))).2.1
  have occ : (fun n => s'.holds ⟨q.root, q.path.take n⟩) =
      (fun n => s.holds ⟨q.root, q.path.take n⟩) := by
    funext n
    have e := congrArg Option.isSome (kept _ ⟨q.path.drop n, List.take_append_drop n q.path⟩)
    simpa [Store.holds, shape] using e
  have pre : q.path.dropLast <+: q.path := by
    rcases rel_nil_or_snoc q.path with h | ⟨l, i, h⟩
    · rw [h]; exact ⟨[], rfl⟩
    · rw [h, (rel_snoc_last l i).2]; exact ⟨[i], rfl⟩
  unfold Store.placeExists
  rw [root, occ]
  cases q.path.getLast? with
  | none => rfl
  | some i =>
    congr 1
    have test := congrArg (fun k : Option Nat => decide (i < k.getD 0)) (kept _ pre)
    refine Eq.trans ?left (test.trans ?right)
    case' left => cases s'.get? ⟨q.root, q.path.dropLast⟩
    case' right => cases s.get? ⟨q.root, q.path.dropLast⟩
    all_goals
      first
      | solve | simp [shape]
      | rename_i h
        cases h with
        | owned v => cases v <;> simp [shape] <;> exact decide_eq_decide.mpr Iff.rfl
        | ref | range => simp [shape]


variable {s t u : Store} {p q : Place} {w : Option Held}

theorem put_acts (hp : s.put p w = some t) : t.acts = s.acts := by
  obtain ⟨r, l⟩ := p
  cases l with
  | nil => rw [Store.put_root] at hp; cases hp; cases w <;> rfl
  | cons i l =>
    simp only [Store.put] at hp
    split at hp <;> try contradiction
    all_goals obtain ⟨_, _, rfl⟩ := WinFacts.map_some hp; rfl

theorem put_agrees (hp : s.put p w = some t) (apart : p.overlaps q = false) :
    PlaceAgrees s t q := by
  have sep : ∀ r, q.covers r = true → p.covers r ≠ true ∧ r.covers p ≠ true := by
    intro r hr
    have e := ov_apart_of_covers apart (ov_covers_refl p) hr
    simp [Place.overlaps] at e
    simp [e.1, e.2]
  refine ⟨(put_exists hp (sep q (ov_covers_refl q)).1).symm, ?_⟩
  intro r hr
  exact ((put_shape hp (sep r hr).1).2.2 (sep r hr).2).symm

theorem same (s : Store) (p : Place) : PlaceAgrees s s p :=
  ⟨rfl, fun _ _ => rfl⟩

theorem chain (h : PlaceAgrees s t p) (k : PlaceAgrees t u p) : PlaceAgrees s u p :=
  ⟨h.1.trans k.1, fun q hq => (h.2 q hq).trans (k.2 q hq)⟩

theorem by_root (ex : s.rootExists p.root = t.rootExists p.root)
    (eq : s.root? p.root = t.root? p.root) : PlaceAgrees s t p := by
  constructor
  · simp only [Store.placeExists, Store.holds, Store.get?, ex, eq]
  · intro q hq
    simp only [Store.get?, (ov_covers_iff.mp hq).1, eq]

theorem missing (hs : RootsExist s) {r : Root} (hr : s.rootExists r ≠ true) :
    s.root? r = none := by
  unfold Store.root?
  cases h : s.roots.find? (·.1 == r) with
  | none => rfl
  | some a =>
    have he : a.1 = r := by simpa using List.find?_some h
    subst r
    exact (hr (hs _ _ (List.mem_of_find?_eq_some h))).elim

/-! ## From the entry of a step to an intermediate machine -/

variable {P : Type} {b m n : Machine P}

/-- A call takes the next activation number of its origin. A child
takes number zero on a new origin, even when run in order. -/
structure Bounds (acts : List ActId) (count : StrandId → Counts) : Prop where
  pos : ∀ o, 0 < (count o).acts
  number : ∀ a ∈ acts, a.2 < (count a.1).acts
  child : ∀ o i, (o ++ [i], 0) ∈ acts → i < (count o).started

def Valid (m : Machine P) : Prop :=
  m.record = true ∧ RootsExist m.store ∧ Bounds m.store.acts m.counts

def Away (ks : List EvKind) (p : Place) : Prop :=
  ∀ a : Access, .access a ∈ ks → a.writes = true → a.place.overlaps p = false

/-- We only need to compare live roots. At the end, unchanged activation
membership and populated roots' liveness also settle absent bindings. -/
def Progress (b m : Machine P) : Prop :=
  Valid m ∧ ∃ es : List Event, m.trace.toList = b.trace.toList ++ es ∧
    ∀ p, b.store.rootExists p.root = true → m.store.rootExists p.root = true →
      Away (es.map Event.kind) p → PlaceAgrees b.store m.store p

theorem entry (h : Valid m) : Progress m m :=
  ⟨h, [], by simp, fun p _ _ _ => same _ p⟩

theorem Progress.finish (h : Progress b m) (hb : Valid b) (out : ¬ InFootprint b m p) :
    PlaceAgrees b.store m.store p := by
  obtain ⟨hm, es, trace, frame⟩ := h
  have ex : b.store.rootExists p.root = m.store.rootExists p.root := by
    cases e : p.root with
    | binding a name =>
      have ht : a ∈ b.store.acts ↔ a ∈ m.store.acts :=
        Classical.byContradiction fun hn => out (.inr ⟨a, name, e, hn⟩)
      simp [Store.rootExists, ht]
    | _ => rfl
  by_cases root : b.store.rootExists p.root = true
  · apply frame p root (ex ▸ root)
    intro a ha hw
    obtain ⟨e, he, hk⟩ := List.mem_map.mp ha
    have events : stepEvents b m = es := by
      unfold stepEvents
      rw [trace, show b.trace.size = b.trace.toList.length by simp, List.drop_left]
    cases ho : a.place.overlaps p with
    | false => rfl
    | true => exact (out (.inl ⟨e, by rw [events]; exact he, a, hk, hw, ho⟩)).elim
  · exact by_root ex ((missing hb.2.1 root).trans
      (missing hm.2.1 (fun ht => root (ex.trans ht))).symm)

/-- Each segment contributes its own events. Only the recorded writes
of this segment have to account for its changes to the store. -/
theorem Progress.written (h : Progress b m) (id : StrandId) (ks : List EvKind)
    (roots : RootsExist t) (acts : t.acts = m.store.acts)
    (frame : ∀ p, Away ks p → PlaceAgrees m.store t p) :
    Progress b (({ m with store := t } : Machine P).emit id ks) := by
  obtain ⟨⟨recOn, _, bd⟩, es, trace, prev⟩ := h
  let ev := fun k => (⟨id, k, m.originOf id⟩ : Event)
  unfold Machine.emit
  rw [if_pos (show ({ m with store := t } : Machine P).record = true from recOn)]
  refine ⟨⟨recOn, roots, ?_⟩, es ++ ks.map ev, ?_, ?_⟩
  · change Bounds t.acts m.counts
    rwa [acts]
  · simp only [Array.toList_append, List.toList_toArray, trace, List.append_assoc] <;> rfl
  · intro p first last away
    have old : m.store.rootExists p.root = true := by
      change t.rootExists p.root = true at last
      cases hr : p.root <;> simp [Store.rootExists, hr, acts] at last ⊢ <;> assumption
    have ks' : (ks.map ev).map Event.kind = ks := by simp [List.map_map, Function.comp_def, ev]
    rw [List.map_append, ks'] at away
    exact chain (prev p first old fun a ha => away a (List.mem_append_left _ ha))
      (frame p fun a ha => away a (List.mem_append_right _ ha))

theorem Progress.emit (h : Progress b m) (id : StrandId) (ks : List EvKind) :
    Progress b (m.emit id ks) :=
  h.written id ks h.1.2.1 rfl (fun p _ => same _ p)

theorem Progress.put (h : Progress b m) (id : StrandId) (ks : List EvKind)
    {a : Access} (hp : m.store.put a.place w = some t) (roots : RootsExist t)
    (ha : EvKind.access a ∈ ks) (hw : a.writes = true) :
    Progress b (({ m with store := t } : Machine P).emit id ks) :=
  h.written id ks roots (put_acts hp) fun _ away => put_agrees hp (away a ha hw)

theorem write_mem (a : Access) (p : Place) (v : Held) :
    EvKind.access a ∈ EvKind.ofWrite a p v := by
  unfold EvKind.ofWrite RowEvent.ofWrite
  split <;> exact List.mem_cons_self

theorem Progress.lifecycle (h : Progress b m) {id : StrandId} {hs : List ObjId} {v : Held}
    (ok : lifecycleWrite m id hs p v = .ok n) : Progress b n := by
  simp only [lifecycleWrite] at ok
  split at ok
  · rename_i t hd hp
    cases ok
    exact h.put id _ (a := { kind := .write, place := p }) hp
      (h.1.2.1.of_access hd hp) (write_mem _ _ _) rfl
  · cases ok

theorem trace_note : ∀ (as : List Access) (m : Machine P), (m.noteClaims as).trace = m.trace
  | [], _ => rfl
  | a :: as, m => by
    have ih := trace_note as
    unfold Machine.noteClaims at ih ⊢
    rw [List.foldl_cons, ih]
    split <;> (try split) <;> rfl

theorem Progress.claims (h : Progress b m) (as : List Access) : Progress b (m.noteClaims as) := by
  have eq : (m.noteClaims as).counts = m.counts := by
    funext o
    simp only [Machine.counts, Machine.noteClaims_origins]
  simpa only [Progress, Valid, Machine.noteClaims_store, Machine.noteClaims_record,
    eq, trace_note] using h

theorem row {r : StrandReach} {start : Row P} {es : List RowEvent} {ctl : Control P}
    (ok : execRow r start s [] = .ok t es ctl) :
    t.acts = s.acts ∧ ∀ p, Away (es.map RowEvent.toEvKind) p → PlaceAgrees s t p := by
  refine execRow_induction _ _ _ _ _ _ ok (fun u acc => u.acts = s.acts ∧
    ∀ p, Away (acc.map RowEvent.toEvKind) p → PlaceAgrees s u p)
    ⟨rfl, fun p _ => same _ p⟩ ?_
  intro instr u acc a added next v _ step _ ih
  suffices move : v.acts = u.acts ∧ ∀ p, Away (added.map RowEvent.toEvKind) p → PlaceAgrees u v p by
    refine ⟨move.1.trans ih.1, fun p away => ?_⟩
    rw [List.map_append] at away
    exact chain (ih.2 p fun x hx => away x (List.mem_append_left _ hx))
      (move.2 p fun x hx => away x (List.mem_append_right _ hx))
  cases step with
  | read => exact ⟨rfl, fun p _ => same _ p⟩
  | consume ha _ _ hp =>
    subst a
    exact ⟨put_acts hp, fun _ away => put_agrees hp (away _ List.mem_cons_self rfl)⟩
  | write ha _ hp =>
    subst a
    exact ⟨put_acts hp, fun _ away => put_agrees hp (away _ (write_mem _ _ _) rfl)⟩
  | @claim _ _ _ _ _ _ value _ ha _ _ _ hp =>
    subst a
    cases value with
    | none => cases hp; exact ⟨rfl, fun p _ => same _ p⟩
    | some _ =>
      exact ⟨put_acts hp, fun _ away => put_agrees hp (away _ List.mem_cons_self rfl)⟩

/-! ## Beginning and ending activations -/

variable {o : StrandId} {a : ActId}

theorem counts_eq (m : Machine P) (o : StrandId) (c : Counts) :
    (m.setCounts o c).counts o = c := by
  simp [Machine.setCounts, Machine.counts]

theorem counts_ne (m : Machine P) {i o : StrandId} (c : Counts) (hne : i ≠ o) :
    (m.setCounts o c).counts i = m.counts i := by
  have keep := own_find?_filter_of_keeps (fun x : StrandId × Counts => x.1 != o)
    (fun x => x.1 == i) (fun x hx => by simp [beq_iff_eq.mp hx, hne]) m.origins
  have miss : (o == i) = false := by simp [Ne.symm hne]
  simp only [Machine.setCounts, Machine.counts, List.find?_cons, miss, keep]

theorem larger (m : Machine P) (o : StrandId) (c : Counts)
    (ha : (m.counts o).acts ≤ c.acts) (hs : (m.counts o).started ≤ c.started) (i : StrandId) :
    (m.counts i).acts ≤ ((m.setCounts o c).counts i).acts ∧
    (m.counts i).started ≤ ((m.setCounts o c).counts i).started := by
  by_cases eq : i = o
  · subst i; rw [counts_eq]; exact ⟨ha, hs⟩
  · rw [counts_ne _ _ eq]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem Bounds.increase {acts : List ActId} {f g : StrandId → Counts} (h : Bounds acts f)
    (le : ∀ i, (f i).acts ≤ (g i).acts ∧ (f i).started ≤ (g i).started) :
    Bounds acts g :=
  ⟨fun i => Nat.lt_of_lt_of_le (h.pos i) (le i).1,
    fun x hx => Nat.lt_of_lt_of_le (h.number x hx) (le x.1).1,
    fun i k hx => Nat.lt_of_lt_of_le (h.child i k hx) (le i).2⟩

theorem Progress.count (h : Progress b m) (o : StrandId) (c : Counts)
    (ha : (m.counts o).acts = c.acts) (hs : (m.counts o).started = c.started) :
    Progress b (m.setCounts o c) :=
  ⟨⟨h.1.1, h.1.2.1, h.1.2.2.increase (larger m o c (Nat.le_of_eq ha) (Nat.le_of_eq hs))⟩, h.2⟩

theorem bind_acts (s : Store) (a : ActId) (args : List (String × Held)) :
    (bindArgs s a args).acts = a :: s.acts := by
  suffices ∀ t : Store, (args.foldl (fun x nv => x.setRoot (.binding a nv.1) (some nv.2)) t).acts =
      t.acts from this (s.beginActivation a)
  induction args with
  | nil => exact fun _ => rfl
  | cons _ _ ih => intro t; exact ih _

theorem bind_root (s : Store) (a : ActId) (args : List (String × Held)) (r : Root)
    (ne : ∀ x, r ≠ .binding a x) : (bindArgs s a args).root? r = s.root? r := by
  suffices ∀ t : Store, (args.foldl (fun x nv => x.setRoot (.binding a nv.1) (some nv.2)) t).root? r =
      t.root? r from this (s.beginActivation a)
  induction args with
  | nil => exact fun _ => rfl
  | cons nv _ ih =>
    intro t
    rw [List.foldl_cons, ih, Store.root?_setRoot_other _ _ (ne nv.1)]

/-- Only launches grow the activation set inside a step. No drop
precedes a launch, so freshness also excludes every root live on entry. -/
def Growing (b m : Machine P) : Prop :=
  Progress b m ∧ ∀ x ∈ b.store.acts, x ∈ m.store.acts

theorem Growing.emit (h : Growing b m) (id : StrandId) (ks : List EvKind) :
    Growing b (m.emit id ks) :=
  ⟨h.1.emit id ks, by rw [Machine.emit_store]; exact h.2⟩

theorem Growing.bind (h : Growing b m) (args : List (String × Held))
    (fresh : a ∉ m.store.acts) (c : Counts) (o : StrandId)
    (bound : Bounds (a :: m.store.acts) (m.setCounts o c).counts) :
    Growing b (({ m with store := bindArgs m.store a args } : Machine P).setCounts o c) := by
  have acts := bind_acts m.store a args
  refine ⟨⟨⟨h.1.1.1, h.1.1.2.1.bind _ _, ?_⟩, ?_⟩, ?_⟩
  · change Bounds (bindArgs m.store a args).acts (m.setCounts o c).counts
    rwa [acts]
  · obtain ⟨es, trace, prev⟩ := h.1.2
    refine ⟨es, trace, fun p first last away => ?_⟩
    have old : m.store.rootExists p.root = true := by
      cases hr : p.root with
      | binding act x =>
        simp [Store.rootExists, hr] at first
        simpa [Store.rootExists] using h.2 act first
      | _ => rfl
    apply chain (prev p first old away)
    refine by_root (old.trans last.symm) (bind_root _ _ _ _ ?_).symm
    intro x eq
    rw [eq] at old
    exact fresh (by simpa [Store.rootExists] using old)
  · intro x hx
    change x ∈ (bindArgs m.store a args).acts
    rw [acts]
    exact List.mem_cons_of_mem _ (h.2 x hx)

theorem Growing.call (h : Growing b m) (o : StrandId) (args : List (String × Held)) :
    let c := m.counts o
    let a := (o, c.acts)
    Growing b (({ m with store := bindArgs m.store a args } : Machine P).setCounts o
      { c with acts := c.acts + 1 }) := by
  let c := m.counts o
  let d := { c with acts := c.acts + 1 }
  have bd := h.1.1.2.2
  have old := bd.increase (larger m o d (Nat.le_succ _) (Nat.le_refl _))
  apply h.bind
  · exact fun ha => Nat.lt_irrefl _ (bd.number _ ha)
  · refine ⟨old.pos, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp only [counts_eq]; exact Nat.lt_succ_self _
      · exact old.number x hx
    · intro i k hx
      rcases List.mem_cons.mp hx with eq | hx
      · exact (Nat.ne_of_gt (bd.pos o) (congrArg Prod.snd eq).symm).elim
      · exact old.child _ _ hx

theorem Growing.start (h : Growing b m) (o : StrandId) (args : List (String × Held)) :
    let c := m.counts o
    let a := (o ++ [c.started], 0)
    Growing b (({ m with store := bindArgs m.store a args } : Machine P).setCounts o
      { c with started := c.started + 1 }) := by
  let c := m.counts o
  let d := { c with started := c.started + 1 }
  have bd := h.1.1.2.2
  have old := bd.increase (larger m o d (Nat.le_refl _) (Nat.le_succ _))
  apply h.bind
  · exact fun ha => Nat.lt_irrefl _ (bd.child o _ ha)
  · refine ⟨old.pos, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact old.pos _
      · exact old.number x hx
    · intro i k hx
      rcases List.mem_cons.mp hx with eq | hx
      · have rev : k :: i.reverse = c.started :: o.reverse := by
          simpa using congrArg List.reverse (congrArg Prod.fst eq)
        obtain ⟨hk, hi⟩ := List.cons.inj rev
        have io : i = o := by simpa using congrArg List.reverse hi
        rw [io, hk, counts_eq]
        exact Nat.lt_succ_self _
      · exact old.child _ _ hx

theorem Progress.drop (h : Progress b m) (a : ActId) :
    Progress b { m with store := m.store.dropActivation a } := by
  obtain ⟨⟨recOn, roots, bd⟩, es, trace, prev⟩ := h
  refine ⟨⟨recOn, roots.drop a, bd.pos, ?_, ?_⟩, es, trace, ?_⟩
  · exact fun x hx => bd.number x (List.mem_filter.mp hx).1
  · exact fun i k hx => bd.child i k (List.mem_filter.mp hx).1
  intro p first last away
  change (m.store.dropActivation a).rootExists p.root = true at last
  have old : m.store.rootExists p.root = true := by
    cases hr : p.root with
    | binding act x =>
      simp [hr, Store.dropActivation, Store.rootExists] at last
      simpa [Store.rootExists] using last.1
    | _ => rfl
  apply chain (prev p first old away)
  apply by_root (old.trans last.symm)
  let keep := fun x : Root × Held => match x.1 with
    | .binding i _ => i != a
    | _ => true
  have ok : ∀ x : Root × Held, x.1 == p.root → keep x = true := by
    rintro ⟨r, v⟩ eq
    have e : r = p.root := beq_iff_eq.mp eq
    subst r
    cases hr : p.root <;> simp [keep, hr]
    simp [hr, Store.dropActivation, Store.rootExists] at last
    exact last.2
  change m.store.root? p.root =
    ((m.store.roots.filter keep).find? (·.1 == p.root)).map (·.2)
  rw [own_find?_filter_of_keeps _ _ ok]
  rfl

theorem Progress.dropAll (h : Progress b m) (acts : List ActId) :
    Progress b { m with store := acts.foldl Store.dropActivation m.store } := by
  induction acts generalizing m with
  | nil => exact h
  | cons a acts ih => exact ih (h.drop a)

/-! ## Lifecycle and object events -/

variable {id : StrandId} {obj : ObjId} {pend : List Pending} {holding : List ObjId}
  {receiver : Option Place} {walk : Owned → List ObjId}

theorem Progress.handle (h : Progress b m) (ok : endHandle m id obj receiver = .ok (n, pend)) :
    Progress b n := by
  simp only [endHandle] at ok
  repeat' split at ok
  all_goals cases ok
  all_goals apply Progress.emit; exact h

theorem Progress.handles (h : Progress b m) {os : List ObjId}
    (ok : endHandles m id os = .ok (n, pend)) : Progress b n := by
  induction os generalizing m n pend with
  | nil => cases ok; exact h
  | cons o os ih =>
    unfold endHandles at ok
    split at ok
    · cases ok
    · rename_i m₁ p h₁
      split at ok
      · cases ok
      · rename_i m₂ q h₂
        cases ok
        exact ih (h.handle h₁) h₂

theorem Progress.complete (h : Progress b m) {os : List ObjId}
    (ok : completeStatement m id os = .ok (n, pend)) : Progress b n := by
  induction os generalizing m n pend with
  | nil => cases ok; exact h
  | cons o os ih =>
    unfold completeStatement at ok
    split at ok
    · cases ok
    · rename_i m₁ p h₁
      split at ok
      · cases ok
      · rename_i m₂ q h₂
        cases ok
        exact ih ((h.emit id [.atomicEnd o]).handle h₁) h₂

theorem Progress.beginAtomic (h : Progress b m) (ok : beginStatement m id obj = .ok n) :
    Progress b n := by
  simp only [beginStatement] at ok
  repeat' split at ok
  all_goals cases ok
  apply Progress.emit; exact h

theorem Progress.shareObj (h : Progress b m) (ok : share m id holding obj p = .ok n) :
    Progress b n := by
  simp only [share] at ok
  split at ok
  · split at ok
    · apply Progress.lifecycle _ ok
      apply Progress.emit; exact h
    · cases ok
  · cases ok

theorem Progress.closeObj (h : Progress b m) (ok : close m id holding p q = .ok (n, pend)) :
    Progress b n := by
  simp only [close] at ok
  split at ok
  · rename_i o t hd _ _ hp
    apply Progress.handle _ ok
    let a : Access := { kind := .consume, place := p }
    exact h.put id [.access a, .close o] (a := a) hp (h.1.2.1.of_access hd hp)
      List.mem_cons_self rfl
  · cases ok
  · cases ok

theorem Progress.releasePlace (h : Progress b m) (ok : release walk m id p = .ok (n, pend)) :
    Progress b n := by
  unfold release at ok
  split at ok
  · rename_i v t hg hp
    have hr : m.store.rootExists p.root = true := by
      cases he : m.store.root? p.root with
      | some x => exact h.1.2.1 _ _ (ov_root?_mem he)
      | none => cases ht : p.path <;> simp [Store.get?, ht, he] at hg
    let a : Access := { kind := .consume, place := p }
    have ht := h.put id [.access a] (a := a) hp (h.1.2.1.put hr hp) List.mem_cons_self rfl
    split at ok
    · cases ok; exact ht
    · cases ok; exact ht
    · split at ok
      · exact ht.handles ok
      · apply Progress.handles _ ok
        apply Progress.emit ht
  · cases ok

theorem Progress.life (h : Progress b m) (ok : endOfLife m id obj receiver = .ok (n, pend)) :
    Progress b n := by
  simp only [endOfLife] at ok
  split at ok
  · cases ok
  · rename_i ob hob
    split at ok
    · cases ok
    · cases receiver with
      | none =>
        simp only [Option.isSome_none] at ok
        split at ok
        · cases ok; apply Progress.emit; exact h
        · cases ok
      | some r =>
        let x := (m.setObj obj { ob with live := false }).emit id [.endOfLife obj true]
        have hx : Progress b x := by unfold x; apply Progress.emit; exact h
        let root : Place := ⟨ob.kind.root obj, []⟩
        simp only [Option.isSome_some] at ok
        split at ok
        · cases ok
        · rename_i ex
          split at ok
          · cases ok
          · split at ok
            · cases ok
            · rename_i t hp
              cases ok
              have present : x.store.placeExists r = true := by simpa using ex
              simp [Store.placeExists] at present
              have roots := hx.1.2.1.put_after_removal present.1.1 hp
              apply hx.written id _ roots
              · rw [put_acts hp]; rfl
              · intro p away
                let a : Access := { kind := .consume, place := root }
                let d : Access := { kind := .write, place := r }
                exact chain (put_agrees (Store.put_root x.store root.root none)
                  (away a List.mem_cons_self rfl))
                  (put_agrees hp (away d (by simp [d]) rfl))

theorem lifecycle_origins {v : Held} (ok : lifecycleWrite m id holding p v = .ok n) :
    n.origins = m.origins := by
  simp only [lifecycleWrite] at ok
  split at ok
  · cases ok; rw [Machine.emit_origins]
  · cases ok

theorem Progress.createObj (h : Progress b m) {kind : ObjKind} {v : Owned}
    (ok : create m id holding obj kind walk v p = .ok n) :
    Progress b n ∧ n.origins = m.origins := by
  unfold create at ok
  constructor
  · apply Progress.lifecycle _ ok
    let root : Place := ⟨kind.root obj, []⟩
    let a : Access := { kind := .write, place := root }
    let y : Machine P := { m with
      objects := m.objects ++ [(obj, { kind, handles := 1 })]
      walks := m.walks ++ [(obj, walk)] }
    have hy : Progress b y := h
    exact hy.put id [.create obj, .access a] (a := a)
      (Store.put_root m.store root.root (some (.owned v)))
      (h.1.2.1.set (fun _ _ => by cases kind <;> rfl)) (by simp) rfl
  · rw [lifecycle_origins ok, Machine.emit_origins]

/-! ## Both choices at an overlap site and the writes at a join -/

theorem Growing.members (h : Growing b m) (id o : StrandId) (site : Nat) (cells : List Cell)
    (r : StrandReach) (k : Nat) (entries : List (P × List (String × Held))) :
    Growing b (startMembers m id o site cells r k entries).1 := by
  induction entries generalizing m k with
  | nil => exact h
  | cons e rest ih =>
    obtain ⟨point, args⟩ := e
    simp only [startMembers]
    apply ih
    apply Growing.emit
    exact h.start o _

theorem Growing.ordered (h : Growing b m) (o : StrandId) (site k : Nat)
    (entries : List (P × List (String × Held))) :
    Growing b (inOrderMembers m o site k entries).1 := by
  induction entries generalizing m k with
  | nil => exact h
  | cons e rest ih =>
    obtain ⟨point, args⟩ := e
    simp only [inOrderMembers]
    apply ih
    exact h.start o _

variable {reach : StrandReach} {acts : List ActId}

theorem Progress.reduce (h : Progress b m) {i : Nat} {c : Cell}
    (ok : reduceCell m id reach acts i c = .ok n) : Progress b n := by
  simp only [reduceCell] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; done)
    | (apply Progress.lifecycle _ ok; apply Progress.emit h)
    | (cases ok; apply Progress.emit h)

theorem Progress.reductions (h : Progress b m) {i : Nat} {cells : List Cell}
    (ok : reduceCells m id reach acts i cells = .ok n) : Progress b n := by
  induction cells generalizing m i with
  | nil => cases ok; exact h
  | cons c cs ih =>
    unfold reduceCells at ok
    split at ok
    · rename_i m₁ h₁; exact ih (h.reduce h₁) ok
    · cases ok

theorem Progress.results (h : Progress b m) {ids : List StrandId}
    (ok : joinResults m id reach ids = .ok n) : Progress b n := by
  induction ids generalizing m with
  | nil => cases ok; exact h
  | cons i ids ih =>
    simp only [joinResults] at ok
    repeat' split at ok
    all_goals first
      | (cases ok; done)
      | exact ih h ok
      | (rename_i hw; exact ih (h.lifecycle hw) ok)

/-! ## A whole step -/

variable {C : Type} [Code C P] {c : C} {env : Env} {st : Strand P} {effects : List Effect}

theorem Progress.strand (h : Progress b m) (x : Strand P) : Progress b (m.setStrand x) := h

theorem Progress.countFrom (h : Progress b n) (eq : n.origins = m.origins)
    (o : StrandId) (d : Counts) (ha : (m.counts o).acts = d.acts)
    (hs : (m.counts o).started = d.started) : Progress b (n.setCounts o d) := by
  have sameCounts : n.counts o = m.counts o := by simp only [Machine.counts, eq]
  exact h.count o d (by rw [sameCounts]; exact ha) (by rw [sameCounts]; exact hs)

theorem returning (h : Progress b m) {f : Frame P} {fs : List (Frame P)}
    {result : Option Owned} {acc : List Access} {eff : List Effect}
    (ok : applyControl env m st f fs (.ret result) acc eff = .next n effects) :
    Progress b n := by
  have drop := (h.emit st.id (activationEnd m.store f.act)).drop f.act
  simp only [applyControl] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; done)
    | (cases ok; exact h)
    | (cases ok; exact drop)
    | (cases ok; apply Progress.emit; exact h)
    | (rename_i hw; cases ok; apply Progress.strand; exact drop.lifecycle hw)

theorem control (h : Growing b m) {f : Frame P} {fs : List (Frame P)}
    {ctl : Control P} {acc : List Access} {eff : List Effect}
    (ok : applyControl env m st f fs ctl acc eff = .next n effects) : Progress b n := by
  cases ctl
  case ret => exact returning h.1 ok
  case call point args dest resume =>
    simp only [applyControl] at ok
    cases ok
    let a := (f.origin, (m.counts f.origin).acts)
    have hc := (h.call f.origin args).1.emit st.id (bindEvents a args)
    simp only [Machine.emit, h.1.1.1, ite_true] at hc ⊢
    exact hc
  case start point args dest next =>
    simp only [applyControl] at ok
    cases ok
    apply Progress.strand
    apply Progress.emit
    exact (h.start f.origin args).1
  case overlap members cells next =>
    let o := f.origin
    let d := m.counts o
    have hs : Growing b (m.setCounts o { d with sites := d.sites + 1 }) :=
      ⟨h.1.count o _ rfl rfl, h.2⟩
    simp only [applyControl] at ok
    split at ok
    · cases ok
      exact (hs.members st.id o d.sites cells st.reach 0 members).1
    · cases ok
      apply Progress.strand
      apply Progress.emit
      exact (hs.ordered o d.sites 0 members).1
  case create =>
    simp only [applyControl] at ok
    split at ok
    · rename_i hc
      cases ok
      obtain ⟨hp, eq⟩ := h.1.createObj hc
      apply Progress.strand
      exact hp.countFrom eq _ _ rfl rfl
    · cases ok
  case share =>
    simp only [applyControl] at ok
    split at ok
    · rename_i hs; cases ok; apply Progress.strand; exact h.1.shareObj hs
    · cases ok
  case close =>
    simp only [applyControl] at ok
    split at ok
    · rename_i hc; cases ok; apply Progress.strand; exact h.1.closeObj hc
    · cases ok
  case scopeExit ends rel next =>
    simp only [applyControl] at ok
    split at ok
    · cases ok
      apply Progress.strand
      split
      · exact h.1
      · exact h.1.emit _ _
    · cases ok
  case atomicBegin =>
    simp only [applyControl] at ok
    split at ok
    · cases ok
    · split at ok
      · rename_i ho; cases ok; apply Progress.strand; exact h.1.beginAtomic ho
      · cases ok
  case atomicEnd =>
    simp only [applyControl] at ok
    split at ok
    · rename_i ho; cases ok; apply Progress.strand; exact h.1.complete ho
    · cases ok
  case host =>
    simp only [applyControl] at ok
    split at ok
    · cases ok
    · cases ok
      apply Progress.strand
      exact (h.1.emit st.id [.hostCall]).countFrom (Machine.emit_origins _ _ _) _ _ rfl rfl
  case hostNow =>
    simp only [applyControl] at ok
    split at ok
    · rename_i hw
      cases ok
      have hp := (h.1.emit st.id [.hostNow acc]).lifecycle hw
      apply Progress.strand
      exact hp.countFrom ((lifecycle_origins hw).trans (Machine.emit_origins _ _ _)) _ _ rfl rfl
    · cases ok
  case input =>
    simp only [applyControl] at ok
    split at ok
    · rename_i hw
      cases ok
      apply Progress.strand
      exact (h.1.lifecycle hw).countFrom (lifecycle_origins hw) _ _ rfl rfl
    · cases ok
  case endExecution =>
    simp only [applyControl] at ok
    cases ok
    apply Progress.emit; exact h.1
  all_goals
    simp only [applyControl] at ok
    repeat' split at ok
    all_goals cases ok
    all_goals exact h.1

theorem running (h : Valid m) (ok : rowStep c env m st = .next n effects) :
    Progress m n := by
  unfold rowStep at ok
  split at ok
  · cases ok
  · split at ok
    · cases ok
    · rename_i t es ctl exec
      obtain ⟨acts, frame⟩ := row exec
      apply control _ ok
      refine ⟨((entry h).written st.id _ (h.2.1.row exec) acts frame).claims _, ?_⟩
      simp only [Machine.noteClaims_store, Machine.emit_store, acts]
      exact fun _ hx => hx

theorem pending (h : Valid m) {owed : Pending}
    (ok : pendingStep m st owed = .next n effects) : Progress m n := by
  cases owed <;> simp only [pendingStep] at ok <;> split at ok
  all_goals first
    | (cases ok; done)
    | (rename_i hr; cases ok; apply Progress.strand; exact (entry h).releasePlace hr)
    | (rename_i he; cases ok; apply Progress.strand; exact (entry h).life he)

theorem atomic (h : Valid m) {header : Atomic} {seen : List (Held × Nat)} {next : P}
    (ok : atomicStep m st obj header seen next = .next n effects) : Progress m n := by
  unfold atomicStep at ok
  split at ok
  · rename_i p _
    obtain ⟨root, path⟩ := p
    cases root <;> try simp only at ok
    all_goals try split at ok
    all_goals cases ok
    apply Progress.strand
    apply Progress.emit (entry h)
  repeat' split at ok
  all_goals first
    | (cases ok; done)
    | (cases ok; exact entry h)
    | (cases ok; apply Progress.strand; apply Progress.emit (entry h))

theorem strandStep (h : Valid m) (ok : stepStrand c env m id = .next n effects) :
    Progress m n := by
  unfold stepStrand at ok
  split at ok
  · cases ok
  · split at ok
    · cases ok
    · split at ok
      · cases ok
      · split at ok
        · cases ok
        · split at ok
          · exact pending h ok
          · split at ok
            · exact running h ok
            · rename_i ids cells next _
              split at ok
              · cases ok
              · split at ok
                · rename_i m₁ h₁
                  split at ok
                  · rename_i m₂ h₂
                    cases ok
                    have hp := ((entry h).emit id (ids.map EvKind.join)).reductions h₁
                    apply Progress.strand
                    apply Progress.dropAll
                    apply Progress.emit
                    exact hp.results h₂
                  · cases ok
                · cases ok
            · split at ok
              · rename_i hw; cases ok
                exact ((entry h).emit id [.hostOutcome]).lifecycle hw
              · cases ok
            · exact atomic h ok

theorem step (h : Valid m) (ok : stepBy c env m id = some n) : Progress m n := by
  unfold stepBy at ok
  split at ok
  · rename_i x es raw
    split at ok
    · cases ok; have result := strandStep h raw; exact result
    · cases ok
  · cases ok

theorem reached (r : Reaches c env (Machine.start c) m) : Valid m := by
  refine reaches_invariant Valid ?_ (fun _ _ _ _ h ok => (step h ok).1) r
  refine ⟨rfl, by simp [RootsExist, Machine.start], fun _ => Nat.zero_lt_succ _, ?_, ?_⟩
  · intro a ha
    simp [Machine.start] at ha
    subst a
    exact Nat.zero_lt_succ _
  · intro o k hk
    have e : o ++ [k] = [] := congrArg Prod.fst (List.mem_singleton.mp hk)
    simp at e

end PlaceFrame

theorem memberPlaceFrame : MemberPlaceFrame := by
  intro C P inst c env u v id p r ok out
  have h := PlaceFrame.reached r
  exact (PlaceFrame.step h ok).finish h out

end Kernel
