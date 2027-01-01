module

public import Whitefoot.OwnProofs.SuffixOverlap
public import Whitefoot.OwnProofs.TargetIdentities
public import Whitefoot.OwnProofs.Common

/-!
# Comparing two selections at one access [OWN-7, REF-1, REF-2, WIN-2]

The answers come from the node's entry. Bounds, shapes and the selections
of the compared paths come from the store just before the access.
-/

@[expose] public section


namespace Kernel
namespace RowComparison

open Joins

variable {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation}
  {entry now : Store} {act : ActId} {pr : Query Ty → Bool} {c : Ctx Ty}
  {x y u v : Sel} {p q : RPlace Ty} {l r : Loc Ty} {G : TargetMap}
  {s t : List (StepR Ty)}

/-! ## Enclosure, including the base of an empty range -/

theorem flip {a b : Place} (h : a.overlaps b = false) : b.overlaps a = false := by
  obtain ⟨hab, hba⟩ := Bool.or_eq_false_iff.mp h
  exact Bool.or_eq_false_iff.mpr ⟨hba, hab⟩

theorem swap (h : x.beside y) : y.beside x :=
  ⟨fun b hb a ha => ov_clear_flip (h.1 a ha b hb), h.2.2, h.2.1⟩

theorem apart_of_walk
    (h : ApartBaseO (some x) (some y) ∧ ApartBaseO (some y) (some x)) : x.Apart y := by
  have base {u v : Sel} (h : ApartBaseO (some u) (some v)) :
      ∀ w ∈ u.reach, ∀ b ∈ v.base?, w.strikes b = false := by
    intro w hw b hb
    cases v with
    | one => cases hb
    | elems p es =>
      cases (show some p = some b from hb)
      exact h.2 w hw b es rfl
  exact ⟨h.1.1, base h.1, base h.2⟩

theorem beside_of_walk
    (h : ApartBaseO (some x) (some y) ∧ ApartBaseO (some y) (some x)) : x.beside y :=
  (apart_of_walk h).beside

/-- Two selections whose reach and bases have different roots outside every
frozen value are apart. -/
theorem apart_of_roots
    (h : ∀ a, a ∈ x.places ∨ x.base?.map RunBase.toPlace = some a →
      ∀ b, b ∈ y.places ∨ y.base?.map RunBase.toPlace = some b →
        a.root.isFrozen = false → b.root.isFrozen = false → a.root ≠ b.root) :
    x.Apart y := by
  have from_ {u : Sel} {w : Place} (hw : w ∈ u.reach) :
      ∃ a : Place, (a ∈ u.places ∨ u.base?.map RunBase.toPlace = some a) ∧ a.root = w.root := by
    cases u with
    | one p => exact ⟨w, .inl hw, rfl⟩
    | elems b es =>
      rcases ov_reach_elems.mp (show w ∈ ovReach (some (.elems b es)) from hw) with hw | ⟨_, rfl⟩
      · exact ⟨w, .inl hw, rfl⟩
      · exact ⟨b.toPlace, .inr rfl, rfl⟩
  have based {u : Sel} {b : RunBase} (hb : b ∈ u.base?) : u.base?.map RunBase.toPlace = some b.toPlace := by
    rw [show u.base? = some b from hb]
    rfl
  refine ⟨fun w hw z hz => ?_, fun w hw b hb => ?_, fun w hw b hb => ?_⟩
  · obtain ⟨a, ha, ea⟩ := from_ hw
    obtain ⟨b, hb, eb⟩ := from_ hz
    exact ov_clear_of fun nfw nfz => ov_outside (ov_overlaps_of_root (by
      rw [← ea] at nfw ⊢
      rw [← eb] at nfz ⊢
      exact h a ha b hb nfw nfz))
  · obtain ⟨a, ha, ea⟩ := from_ hw
    exact ov_clear_strikes (ov_clear_of fun nfw nfb => ov_outside (ov_overlaps_of_root (by
      rw [← ea] at nfw ⊢
      exact h a ha b.toPlace (.inr (based hb)) nfw nfb)))
  · obtain ⟨a, ha, ea⟩ := from_ hw
    exact ov_clear_strikes (ov_clear_of fun nfw nfb => ov_outside (ov_overlaps_of_root (by
      rw [← ea] at nfw ⊢
      exact (h b.toPlace (.inr (based hb)) a ha nfb nfw).symm)))

theorem present {st : Store} {o : Option Sel} (h : EnclosesIn st o x.places x.base?) : ∃ z, o = some z := by
  have no {q : Place} (h : Covered st none q) : False := by
    rcases h with ⟨_, hw, _⟩ | ⟨_, hw, _⟩
    · exact ov_cell_none hw
    · exact ov_reach_none hw
  cases o with
  | some z => exact ⟨z, rfl⟩
  | none =>
    cases x with
    | one w => exact (no (h.1 w (by simp [Sel.places]))).elim
    | elems b es =>
      rcases h.2 b rfl with hw | ⟨_, _, he, _, _⟩
      · exact (no hw).elim
      · contradiction

/-- What an enclosed selection reaches outside every frozen value lies under
what the outer reaches. -/
theorem reach_under (h : Encloses (some u) x.places x.base?) :
    ∀ w ∈ x.reach, w.root.isFrozen = false → ∃ a ∈ u.reach, a.covers w = true := by
  intro w hw nf
  cases x with
  | one p => exact (h.1 w hw nf).reach
  | elems b es =>
    rcases ov_reach_elems.mp (show w ∈ ovReach (some (.elems b es)) from hw) with hw | ⟨map, rfl⟩
    · exact (h.1 w hw nf).reach
    · rcases h.2 b rfl nf with hu | ⟨_, es', he, hp, hk⟩
      · obtain ⟨a, ha, cov⟩ := hu.reach
        exact ⟨a, ha, ov_covers_trans cov (ov_covers_below b _)⟩
      · cases he
        rw [← hp]
        exact ⟨_, ov_reach_elems.mpr (.inr ⟨hk.trans map, rfl⟩), ov_covers_refl _⟩

theorem apart_under (h : u.Apart v) (hx : Encloses (some u) x.places x.base?)
    (hy : Encloses (some v) y.places y.base?) : x.Apart y := by
  have misses {u v x y : Sel} (h : u.Apart v) (hx : Encloses (some u) x.places x.base?)
      (hy : Encloses (some v) y.places y.base?) :
      ∀ w ∈ x.reach, ∀ b ∈ y.base?, w.strikes b = false := by
    intro w hw b hb
    refine ov_outside_of fun nf => ?_
    cases hc : w.covers b with
    | false => rfl
    | true =>
      refine hc.symm.trans (ov_unfrozen nf ?_)
      obtain ⟨a, ha, haw⟩ := reach_under hx w hw nf
      rcases hy.2 b hb (by rw [ov_frozen_covers hc]; exact nf) with hu | ⟨base, es, he, hp, _⟩
      · obtain ⟨d, hd, hdb⟩ := hu.reach
        exact ov_clear_strikes (ov_clear_covers (h.1 a ha d hd) haw hdb)
      · cases he
        rw [← hp]
        exact ov_strikes_under (h.2.1 a ha base rfl) haw
  refine ⟨?_, misses h hx hy, misses h.swap hy hx⟩
  intro w hw z hz
  refine ov_clear_of fun nfw nfz => ?_
  obtain ⟨a, ha, haw⟩ := reach_under hx w hw nfw
  obtain ⟨b, hb, hbz⟩ := reach_under hy z hz nfz
  exact ov_clear_covers (h.1 a ha b hb) haw hbz

theorem beside_under (h : u.Apart v) (hx : Encloses (some u) x.places x.base?)
    (hy : Encloses (some v) y.places y.base?) : x.beside y :=
  (apart_under h hx hy).beside

omit [DecidableEq Ty] in
theorem query_apart (h : (Query.apart p q).holds tc val entry act = true)
    (hp : concretize tc val entry act p = some u) (hq : concretize tc val entry act q = some v) :
    u.Apart v := by
  have neg (b : Bool) : (!b) = true ↔ b = false := by cases b <;> decide
  simp only [Query.holds, hp, hq, Option.map_some, Option.getD_some, Option.bind_some,
    Bool.and_eq_true, List.all_eq_true, neg] at h
  refine ⟨h.1.1, ?_, ?_⟩
  · intro w hw b hb
    have eq : v.base? = some b := hb
    simpa [eq] using h.1.2 w hw
  · intro w hw b hb
    have eq : u.base? = some b := hb
    simpa [eq] using h.2 w hw

omit [DecidableEq Ty] in
theorem query_of_apart (hu : concretize tc val entry act p = some u)
    (hv : concretize tc val entry act q = some v) (apart : u.Apart v) :
    (Query.apart p q).holds tc val entry act = true := by
  have neg (b : Bool) : (!b) = true ↔ b = false := by cases b <;> decide
  simp only [Query.holds, hu, hv, Option.map_some, Option.getD_some, Option.bind_some,
    Bool.and_eq_true, List.all_eq_true, neg]
  refine ⟨⟨apart.1, ?_⟩, ?_⟩
  · intro w hw
    cases h : v.base? with
    | none => rfl
    | some b => exact apart.2.1 w hw b h
  · intro w hw
    cases h : u.base? with
    | none => rfl
    | some b => exact apart.2.2 w hw b h

theorem covering_encloses {a : Bool} (h : CoveringSelection c val entry now act p x q a u) :
    Encloses (some u) x.places x.base? := by
  refine ⟨fun q hq nf => ov_holds_iff.mp (h.2.2.2.1 q hq nf), ?_⟩
  intro b hb nf
  rcases h.2.2.2.2 b hb nf with ⟨_, he, hp, hk⟩ | hu
  · cases u with
    | one => cases he
    | elems z es => cases he; exact .inr ⟨_, es, rfl, hp, hk⟩
  · exact .inl (ov_holds_iff.mp hu)

/-- What the root of a compared path selects encloses the comparison's
selection. -/
theorem root_encloses (cut : AtComparedCut tc val entry now act p x) :
    ∃ u, rootSel (formationStore entry now act p.root) act p.root = some u ∧
      Encloses (some u) x.places x.base? := by
  obtain ⟨l, resolved, holds, choice⟩ := cut
  have root : p.root = l.known.root := by
    rcases choice with h | ⟨_, h⟩
    · exact h.1
    · rw [h]
      rfl
  have nd : ∀ a ∈ l.known.steps, a ≠ .deref := by
    intro a ha eq
    subst a
    simp [RPlace.hasDeref, ha] at resolved
  have enclosed := enclosed_of_selects (Bool.and_eq_true_iff.mp holds).1
  rw [ov_conc_fold] at enclosed
  have outer := enclosed_prefix _ _ nd enclosed
  obtain ⟨u, hu⟩ := present outer
  rw [hu] at outer
  rw [root]
  exact ⟨u, hu, outer.outside⟩

/-- Two paths whose roots select different storage reach nothing in common
below them. -/
theorem rootsBeside_apart (h : RootsBeside entry now act p.root q.root)
    (hx : AtComparedCut tc val entry now act p x) (hy : AtComparedCut tc val entry now act q y) :
    x.Apart y := by
  obtain ⟨u, hu, ux⟩ := root_encloses hx
  obtain ⟨v, hv, vy⟩ := root_encloses hy
  exact apart_under (apart_of_roots fun a ha b hb _ _ => h u v hu hv a ha b hb) ux vy

theorem rootsBeside_beside (h : RootsBeside entry now act p.root q.root)
    (hx : AtComparedCut tc val entry now act p x) (hy : AtComparedCut tc val entry now act q y) :
    x.beside y :=
  (rootsBeside_apart h hx hy).beside

theorem compared (h : RowComparisons c val entry now act) (ha : c.proves (.apart p q) = true)
    (hx : AtComparedCut c.tc val entry now act p x) (hy : AtComparedCut c.tc val entry now act q y) :
    x.Apart y := by
  rcases (h p q x y ha hx hy).2 with ⟨_, _, _, _, _, _, hu, hv, _, hab⟩ | ⟨_, apart⟩
  case inr => exact rootsBeside_apart apart hx hy
  exact apart_under (query_apart hab hu.2.1 hv.2.1) (covering_encloses hu) (covering_encloses hv)

/-- A cut of a known path, before any unknown tail. -/
def Cut (tc : TypeCells Ty) (val : Valuation) (now : Store) (act : ActId)
    (p : RPlace Ty) (x : Sel) : Prop :=
  ∃ l : Loc Ty, Joins.Resolved l ∧ locHolds tc val now act l x.places x.base? = true ∧
    p.root = l.known.root ∧ p.steps <+: l.known.steps

theorem Cut.facts (h : Cut tc val now act p x) :
    (∀ a ∈ p.steps, a ≠ .deref) ∧ EnclosesIn now (concretize tc val now act p) x.places x.base? ∧
    OkFrom tc val now (rootSel now act p.root) p.steps := by
  obtain ⟨l, hd, hl, hr, hp⟩ := h
  obtain ⟨hs, hb⟩ := Bool.and_eq_true_iff.mp hl
  obtain ⟨bound, shape⟩ := Bool.and_eq_true_iff.mp hb
  have hbp := bounded_prefix hr hp (pr := fun q => q.holds tc val now act) bound
  have hsp := shaped_prefix hr hp shape
  refine ⟨fun a ha => hd a (hp.subset ha), ?_, ov_okFrom (ov_okAlong_of hbp hsp _ rfl)⟩
  have hen := enclosed_of_selects hs
  obtain ⟨ss, he⟩ := hp
  unfold Joins.Resolved at hd
  rw [← he] at hd
  unfold concretize at hen
  rw [← he, List.foldl_append, ← hr] at hen
  exact enclosed_prefix (tc := tc) (v := val) (st := now) ss (concretize tc val now act p)
    (fun a ha => hd a (List.mem_append.mpr (.inr ha))) hen

/-- Comparison observes owned values and the places a reference selects.
The selecting key sets matter separately to validity. -/
inductive SameLookup : Option Held → Option Held → Prop where
  | same (h) : SameLookup h h
  | ref (p xs ys) : SameLookup (some (.ref p xs)) (some (.ref p ys))
  | range (b es xs ys) : SameLookup (some (.range b es xs)) (some (.range b es ys))

/-- Restoring a selected parameter preserves the observations used by
comparison. A missing parameter would give no such guarantee. -/
theorem formation_lookups (roots : ∀ name, rootSel now act (.refParam name) =
    rootSel entry act (.refParam name)) (p : RPlace Ty)
    (hp : concretize tc val now act p = some x) :
    ∀ r, SameLookup ((formationStore entry now act p.root).root? r) (now.root? r) := by
  rw [ov_conc_fold] at hp
  cases hr : p.root with
  | refParam n =>
    have h := roots n
    have someRoot : rootSel now act (.refParam n) ≠ none := by
      intro hn
      rw [hr, hn, ov_none] at hp
      contradiction
    let k := Root.binding act (entryName n)
    have same : SameLookup (entry.root? k) (now.root? k) := by
      simp only [rootSel] at h someRoot
      dsimp only [k]
      cases he : entry.root? (.binding act (entryName n)) with
      | none =>
        rw [he] at h
        exact absurd h someRoot
      | some e =>
        cases hn : now.root? (.binding act (entryName n)) with
        | none => simp [hn] at someRoot
        | some w =>
          cases w <;> cases e <;> simp [he, hn] at h someRoot
          · cases h
            exact .ref _ _ _
          · obtain ⟨rfl, rfl⟩ := h
            exact .range _ _ _ _
    intro r
    change SameLookup ((now.setRoot k (entry.root? k)).root? r) (now.root? r)
    by_cases he : r = k
    · subst r
      rw [Store.root?_setRoot_self]
      exact same
    · rw [Store.root?_setRoot_other _ _ he]
      exact .same _
  | _ => exact fun _ => .same _

omit [DecidableEq Ty] in
theorem lookups_hold {a b : Store} (h : ∀ r, SameLookup (a.root? r) (b.root? r)) (l : Loc Ty) :
    locHolds tc val a act l x.places x.base? = locHolds tc val b act l x.places x.base? := by
  have get (q : Place) : SameLookup (a.get? q) (b.get? q) := by
    have hr := h q.root
    unfold Store.get?
    generalize a.root? q.root = av, b.root? q.root = bv at hr ⊢
    cases q.path <;> cases hr <;> constructor
  have word : wordAt a = wordAt b := by
    funext q i
    have hg := get (q.below [i])
    unfold wordAt
    generalize a.get? (q.below [i]) = av, b.get? (q.below [i]) = bv at hg ⊢
    cases hg <;> rfl
  have root : rootSel a act = rootSel b act := by
    funext r
    cases r with
    | refParam n =>
      have hr := h (.binding act (entryName n))
      simp only [rootSel]
      generalize a.root? (.binding act (entryName n)) = av,
        b.root? (.binding act (entryName n)) = bv at hr ⊢
      cases hr <;> rfl
    | state n =>
      have hr := h (.binding act n)
      simp only [rootSel]
      generalize a.root? (.binding act n) = av, b.root? (.binding act n) = bv at hr ⊢
      cases hr with
      | ref p _ _ => cases p with
        | mk r s => cases r <;> cases s <;> rfl
      | _ => rfl
    | _ => rfl
  have step : selStep tc val a = selStep tc val b := by
    funext z s
    cases z with
    | elems => cases s <;> rfl
    | one q =>
      have hg := get q
      cases s <;> simp only [selStep, descriptor, word]
      all_goals
        generalize a.get? q = av, b.get? q = bv at hg ⊢
        cases hg <;> rfl
  have conc : concretize tc val a act = concretize tc val b act := by
    funext p
    simp only [concretize, step, root]
  have shape : ∀ z s, Sel.stepShaped tc val a z s = Sel.stepShaped tc val b z s := by
    intro z s
    cases z with
    | elems => cases s <;> rfl
    | one q =>
      have hg := get q
      cases s <;> simp only [Sel.stepShaped, Sel.lenShaped, descriptor, word]
      generalize a.get? q = av, b.get? q = bv at hg ⊢
      cases hg <;> rfl
  have enters : Place.enters a = Place.enters b := enters_congr fun q o => by
    have hg := get q
    unfold HandleIn
    generalize a.get? q = av, b.get? q = bv at hg ⊢
    cases hg with
    | same => exact Iff.rfl
    | _ => exact ⟨fun ⟨_, e, _⟩ => (by cases e), fun ⟨_, e, _⟩ => (by cases e)⟩
  have concrete : concretizesB tc val a act = concretizesB tc val b act := by
    funext k w
    cases k <;> simp only [concretizesB, conc, enters]
  have page : ∀ t k, Sel.pageBound tc a t k = Sel.pageBound tc b t k := by
    intro t k
    funext z
    cases z <;> simp only [Sel.pageBound, word]
  have bound : ∀ p, boundedIn (fun q => q.holds tc val a act) p =
      boundedIn (fun q => q.holds tc val b act) p := by
    intro p
    unfold boundedIn
    apply congrArg (List.all _)
    funext i
    split
    all_goals simp only [Query.holds, lenOf, conc, word, page]
  simp only [locHolds, Loc.boundedAt, shapedAlong, bound, conc, shape]
  cases l <;> simp only [locSelects, concrete, conc]

theorem Cut.comparedAt (roots : ∀ name, rootSel now act (.refParam name) =
    rootSel entry act (.refParam name)) (h : Cut tc val now act p x) :
    AtComparedCut tc val entry now act p x := by
  obtain ⟨l, hd, hl, hr, hp⟩ := h
  have en := enclosed_of_selects (Bool.and_eq_true_iff.mp hl).1
  obtain ⟨z, hz⟩ := present en
  refine ⟨l, ?_, ?_, .inl ⟨hr, hp⟩⟩
  · simpa [RPlace.hasDeref] using show StepR.deref ∉ l.known.steps from fun hh => hd _ hh rfl
  · rw [lookups_hold (formation_lookups roots _ hz)]
    exact hl

/-- The shared comparison only needs ordinary cuts. The full window
question is available separately to users of the row theorem. -/
structure Facts (tc : TypeCells Ty) (pr : Query Ty → Bool) (val : Valuation)
    (entry now : Store) (act : ActId) : Prop where
  cells : LawfulCells tc
  held : heldWellFormed now act = true
  answers : ∀ q, pr q = true → q.answerHolds tc val entry act = true
  apart : ∀ p q x y, pr (.apart p q) = true →
    Cut tc val now act p x → Cut tc val now act q y → x.Apart y

omit [DecidableEq Ty] in
theorem Facts.ranges (f : Facts tc pr val entry now act) : rangesWellFormed now = true :=
  (Bool.and_eq_true_iff.mp f.held).2

omit [DecidableEq Ty] in
theorem Cut.bounded (h : Cut tc val now act p x) : Loc.boundedAt tc val now act (.path p) = true := by
  obtain ⟨l, _, hl, hr, hp⟩ := h
  obtain ⟨bound, shape⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hl).2
  exact Bool.and_eq_true_iff.mpr ⟨bounded_prefix hr hp (pr := fun q => q.holds tc val now act) bound,
    shaped_prefix hr hp shape⟩

theorem Facts.sameStore (cells : LawfulCells tc) (held : heldWellFormed now act = true)
    (answers : ∀ q, pr q = true → q.answerHolds tc val now act = true) : Facts tc pr val now now act := by
  refine ⟨cells, held, answers, ?_⟩
  intro p q x y ha hx hy
  have ex := hx.facts.2.1
  have ey := hy.facts.2.1
  obtain ⟨u, hu⟩ := present ex
  obtain ⟨v, hv⟩ := present ey
  rw [hu] at ex
  rw [hv] at ey
  exact apart_under (query_apart (Query.apart_of_bounded (answers _ ha) hx.bounded hy.bounded) hu hv)
    ex.outside ey.outside

/-! ## Different roots and equal roots -/

theorem root_base (h : passedRefsOutside now act = true) (r : SRoot)
    {b : RunBase} {es : List Place} (he : rootSel now act r = some (.elems b es)) :
    RootOK act r b.root := by
  cases r with
  | binding | constant => cases he
  | state =>
    simp only [rootSel] at he
    split at he <;> cases he
  | refParam n =>
    cases hr : now.root? (.binding act (entryName n)) with
    | none => simp [rootSel, hr] at he
    | some w =>
      cases w with
      | owned | ref => simp [rootSel, hr] at he
      | range a xs keys =>
        simp [rootSel, hr] at he
        obtain ⟨rfl, rfl⟩ := he
        have hp := List.all_eq_true.mp h _ (ov_root?_mem hr)
        simp [passedOutside, ov_isEntryName, Held.support, RefSupport.places, Held.base] at hp
        intro m eq
        simp [outsideAct, eq] at hp

theorem Cut.roots (h : Cut tc val now act p x) (he : passedRefsOutside now act = true) :
    (∀ w ∈ x.places, w.root.isFrozen = false → RootOK act p.root w.root) ∧
      (∀ b ∈ x.base?, b.root.isFrozen = false → RootOK act p.root b.root) := by
  obtain ⟨hd, en, _⟩ := h.facts
  rw [ov_conc_fold] at en
  have top := (enclosed_prefix p.steps _ hd en).outside
  have place (w : Place) (hw : Under (rootSel now act p.root) w) : RootOK act p.root w.root := by
    obtain ⟨z, hz, hzw⟩ := hw.reach
    rw [(ov_covers_iff.mp hzw).1]
    exact ov_root_ok he p.root z hz
  refine ⟨fun w hw nf => place w (top.1 w hw nf), ?_⟩
  intro b hb nf
  rcases top.2 b hb nf with hu | ⟨_, _, e, hp, _⟩
  · exact place b hu
  · rw [← hp]
    exact root_base he _ e

theorem Facts.separate (f : Facts tc pr val entry now act)
    (hx : Cut tc val now act p x) (hy : Cut tc val now act q y)
    (hj : judge tc pr p q = .disjoint) : x.Apart y := by
  unfold judge at hj
  split at hj
  · rename_i hr
    have eq := beq_iff_eq.mp hr
    obtain ⟨_, ex, ox⟩ := hx.facts
    obtain ⟨_, ey, oy⟩ := hy.facts
    obtain ⟨a, ha⟩ := present ex
    obtain ⟨b, hb⟩ := present ey
    rw [ha] at ex
    rw [hb] at ey
    rw [ov_conc_fold] at ha hb
    rw [← eq] at hb oy
    have start := ov_root_sibs (act := act) f.ranges p.root
    have h := ov_besideFrom f.cells f.answers f.ranges hj start.1 (fun _ => start.2) ox oy
    rw [ha, hb] at h
    exact apart_under (apart_of_walk h) ex.outside ey.outside
  split at hj
  · rename_i hr
    have he := (Bool.and_eq_true_iff.mp f.held).1
    have ha := (ov_rootsApartFor hr).1
    obtain ⟨px, bx⟩ := hx.roots he
    obtain ⟨py, by'⟩ := hy.roots he
    have root {r : SRoot} {z : Sel} (hp : ∀ w ∈ z.places, w.root.isFrozen = false → RootOK act r w.root)
        (hb : ∀ b ∈ z.base?, b.root.isFrozen = false → RootOK act r b.root) (a : Place)
        (h : a ∈ z.places ∨ z.base?.map RunBase.toPlace = some a) : a.root.isFrozen = false → RootOK act r a.root := by
      rcases h with h | h
      · exact hp a h
      · obtain ⟨b, eb, rfl⟩ := Option.map_eq_some_iff.mp h
        exact hb b eb
    exact apart_of_roots fun a h b h' nf ng => ov_rootOK_apart ha (root px bx a h nf) (root py by' b h' ng)
  split at hj
  · exact f.apart _ _ _ _ ‹_› hx hy
  · contradiction

theorem Facts.disjoint (f : Facts tc pr val entry now act)
    (hx : Cut tc val now act p x) (hy : Cut tc val now act q y)
    (hj : judge tc pr p q = .disjoint) : x.beside y :=
  (f.separate hx hy hj).beside

/-- The anchor and the mapped walk belong to the same candidate.
Only the anchor must be resolved for the three comparison judgments. -/
structure Selected (tc : TypeCells Ty) (val : Valuation) (now : Store) (act : ActId)
    (G : TargetMap) (l : Loc Ty) (x : Sel) : Prop where
  resolved : Joins.Resolved l
  holds : locHolds tc val now act l x.places x.base? = true
  mapped : match l with
    | .path _ => True
    | .cover _ id ss _ => ∃ start, G id = some start ∧ start.wellFormed = true ∧
        ∃ walk, stepsFrom tc val now start ss = some walk ∧
          walk.matchesCapture ss x.places x.base? = true

theorem selected (h : l.selectsUnder tc val now act G x) : Selected tc val now act G l x := by
  refine ⟨?_, h.2.1, ?_⟩
  · have hd : .deref ∉ l.known.steps := by simpa [RPlace.hasDeref] using h.1
    exact fun a ha e => hd (e ▸ ha)
  · cases l with
    | path => trivial
    | cover => exact h.2.2.2

omit [DecidableEq Ty] in
theorem Selected.cut (h : Selected tc val now act G l x) : Cut tc val now act l.known x :=
  ⟨l, h.resolved, h.holds, rfl, List.prefix_refl _⟩

omit [DecidableEq Ty] in
theorem Selected.shorten (h : Selected tc val now act G l x) (n : Nat) :
    Cut tc val now act (l.known.take n) x :=
  ⟨l, h.resolved, h.holds, rfl, l.known.steps.drop n, List.take_append_drop _ _⟩

omit [DecidableEq Ty] in
theorem Selected.exactPath (h : Selected tc val now act G (.path p) x) :
    ∃ walk, concretize tc val now act p = some walk ∧
      walk.matchesCapture p.steps x.places x.base? = true := by
  have hs := (Bool.and_eq_true_iff.mp h.holds).1
  cases he : concretize tc val now act p with
  | none => simp [locSelects, he] at hs
  | some a => exact ⟨a, rfl, by simpa [locSelects, he] using hs⟩

theorem Selected.apartBefore (hx : Selected tc val now act G l x)
    (hy : Selected tc val now act G r y) (f : Facts tc pr val entry now act)
    (h : separatedBefore tc pr l.known r.known = true) : x.beside y :=
  f.disjoint (hx.shorten _) (hy.shorten _) (beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2)

/-! ## Appending checked steps through a reference -/

omit [DecidableEq Ty] in
theorem shaped (h : stepsFrom tc val now x s = some y) : shapedFrom tc val now x s = true := by
  induction s generalizing x with
  | nil => rfl
  | cons a ss ih =>
    unfold stepsFrom at h
    simp only [List.foldl_cons, Option.bind_some] at h
    cases he : formationStep tc val now x a with
    | none => rw [he, ov_formation_none] at h; contradiction
    | some z =>
      rw [he] at h
      rw [shapedFrom, he, Bool.and_eq_true]
      refine ⟨?_, ih h⟩
      unfold formationStep at he
      split at he
      · exact (Bool.and_eq_true_iff.mp ‹_›).2
      · contradiction

/-- What a checked step selects is enclosed by whatever encloses the selection
it steps from. -/
theorem encloses_step {a : StepR Ty} (hd : a ≠ .deref)
    (he : formationStep tc val now x a = some y)
    {o : Option Sel} (hx : EnclosesIn now o x.places x.base?) :
    EnclosesIn now o y.places y.base? := by
  have eq := (formation_ok he).1
  refine ⟨fun w hw => Covered.enclosed hx ?_, fun b hb => ?_⟩
  · apply Joins.covered_step (tc := tc) (v := val) (st := now) hd
    rw [eq]
    exact .inl (.of_mem hw (ov_covers_refl _))
  · cases y with
    | one => cases hb
    | elems z es =>
      cases hb
      rcases Joins.base_kept (tc := tc) (v := val) (st := now) hd eq rfl rfl with hu | ⟨base, _, h, place, key⟩
      · exact .inl (Covered.enclosed hx (.inl hu))
      · cases h
        rcases hx.2 base rfl with hu | ⟨z, es, hz, hp, hk⟩
        · exact .inl (by rw [← place]; exact hu)
        · exact .inr ⟨z, es, hz, hp.trans place, hk.trans key⟩

omit [DecidableEq Ty] in
theorem snoc_bound {a : StepR Ty} (hc : concretize tc val now act p = some x)
    (he : formationStep tc val now x a = some y) (hb : boundsHold tc val now act p = true)
    (hs : shapedAlong tc val now act p = true) :
    boundsHold tc val now act (p.extend [a]) = true ∧
    shapedAlong tc val now act (p.extend [a]) = true := by
  have ok : x.stepBound tc val now a = true ∧ x.stepShaped tc val now a = true := by
    unfold formationStep at he
    split at he
    · exact Bool.and_eq_true_iff.mp ‹_›
    · contradiction
  have take (i) (hi : i ≤ p.steps.length) : (p.extend [a]).take i = p.take i := by
    simp [RPlace.take, RPlace.extend, List.take_append_of_le_length hi]
  have last : (p.extend [a]).take p.steps.length = p := by
    rw [take _ (Nat.le_refl _)]
    simp [RPlace.take]
  simp only [boundsHold, boundedIn, shapedAlong, List.all_eq_true, List.mem_range] at hb hs ⊢
  constructor <;> intro i hi <;> by_cases lt : i < p.steps.length
  · rw [show (p.extend [a]).steps[i]? = p.steps[i]? from List.getElem?_append_left lt, take _ (Nat.le_of_lt lt)]
    exact hb i lt
  · have eq : i = p.steps.length := by simp [RPlace.extend] at hi; omega
    subst i
    rw [show (p.extend [a]).steps[p.steps.length]? = some a by simp [RPlace.extend], last]
    have hb' := ok.1
    have len : lenOf tc val now act p = x.len? now := by
      cases x <;> simp [lenOf, hc, Sel.len?]
    cases a <;> cases hl : x.len? now <;>
      simp [Query.holds, len, Sel.stepBound, hl, hc] at hb' ⊢ <;> exact hb'
  · rw [show (p.extend [a]).steps[i]? = p.steps[i]? from List.getElem?_append_left lt, take _ (Nat.le_of_lt lt)]
    exact hs i lt
  · have eq : i = p.steps.length := by simp [RPlace.extend] at hi; omega
    subst i
    rw [show (p.extend [a]).steps[p.steps.length]? = some a by simp [RPlace.extend], last, hc]
    exact ok.2

theorem Selected.step {a : StepR Ty} (h : Selected tc val now act G l x)
    (hd : a ≠ .deref) (he : formationStep tc val now x a = some y) :
    Selected tc val now act G (l.extend [a]) y := by
  have hr : Joins.Resolved (l.extend [a]) :=
    (resolved_extend (l := l) (ss := [a]) (allow := fun _ => True)
      ⟨h.resolved, trivial⟩ (by simpa using hd)).1
  obtain ⟨hs, hb⟩ := Bool.and_eq_true_iff.mp h.holds
  have captured (steps : List (StepR Ty)) :
      y.matchesCapture (steps ++ [a]) y.places y.base? = true := by
    apply Sel.matchesCapture_self
    intro page
    exact page_formation_nonempty (by simpa using page) he
  cases l with
  | path p =>
    obtain ⟨walk, hc, hm⟩ := h.exactPath
    have he' := formationStep_prefix (Sel.matchesCapture_prefix hm) hd he
    have h' : concretize tc val now act (p.extend [a]) = some y := by
      rw [show p.extend [a] = ⟨p.root, p.steps ++ [a]⟩ from rfl, ov_conc_snoc, hc]
      exact (formation_ok he').1
    obtain ⟨bound, shape⟩ := Bool.and_eq_true_iff.mp hb
    refine ⟨hr, Bool.and_eq_true_iff.mpr ⟨?_, Bool.and_eq_true_iff.mpr
      (snoc_bound hc he' bound shape)⟩, trivial⟩
    change locSelects tc val now act (.path (p.extend [a])) y.places y.base? = true
    simp only [locSelects, h']
    exact captured p.steps
  | cover anchor id ss _ =>
    obtain ⟨z, hz, hw, walk, hwalk, hm⟩ := h.mapped
    have he' := formationStep_prefix (Sel.matchesCapture_prefix hm) hd he
    refine ⟨hr, Bool.and_eq_true_iff.mpr ⟨cover_iff.mpr
      (encloses_step hd he (cover_iff.mp hs)), hb⟩, z, hz, hw, y, ?_, captured ss⟩
    change stepsFrom tc val now z (ss ++ [a]) = some y
    unfold stepsFrom at hwalk ⊢
    rw [List.foldl_append, hwalk]
    exact he'

theorem Selected.extend (h : Selected tc val now act G l x)
    (hd : .deref ∉ s) (he : stepsFrom tc val now x s = some y) :
    Selected tc val now act G (l.extend s) y := by
  induction s generalizing l x with
  | nil =>
    have eq : x = y := Option.some.inj he
    subst y
    simpa [show l.extend [] = l by cases l <;> simp [Loc.extend, RPlace.extend]] using h
  | cons a ss ih =>
    unfold stepsFrom at he
    simp only [List.foldl_cons, Option.bind_some] at he
    cases ha : formationStep tc val now x a with
    | none => rw [ha, ov_formation_none] at he; contradiction
    | some z =>
      rw [ha] at he
      have eq : l.extend (a :: ss) = (l.extend [a]).extend ss := by
        cases l <;> simp [Loc.extend, RPlace.extend, List.append_assoc]
      rw [eq]
      exact ih (h.step (fun e => hd (by simp [e])) ha)
        (fun hh => hd (List.mem_cons_of_mem _ hh)) he

theorem encloses_steps (hd : .deref ∉ s) (he : stepsFrom tc val now x s = some y)
    {o : Option Sel} (hx : EnclosesIn now o x.places x.base?) : EnclosesIn now o y.places y.base? := by
  induction s generalizing x with
  | nil =>
    have eq : x = y := Option.some.inj he
    subst y
    exact hx
  | cons a ss ih =>
    unfold stepsFrom at he
    simp only [List.foldl_cons, Option.bind_some] at he
    cases ha : formationStep tc val now x a with
    | none => rw [ha, ov_formation_none] at he; contradiction
    | some z =>
      rw [ha] at he
      exact ih (fun hh => hd (List.mem_cons_of_mem _ hh)) he
        (encloses_step (fun e => hd (by simp [e])) ha hx)

omit [DecidableEq Ty] in
theorem encloses_self {st : Store} (x : Sel) : EnclosesIn st (some x) x.places x.base? := by
  refine ⟨fun w hw => .inl (.of_mem hw (ov_covers_refl w)), fun b hb => ?_⟩
  cases x with
  | one => cases hb
  | elems z es => cases hb; exact .inr ⟨_, es, rfl, rfl, rfl⟩

omit [DecidableEq Ty] in
theorem suffix_extend {l : Loc Ty} {steps : List (StepR Ty)} (hl : l.suffixResolved)
    (nd : .deref ∉ steps) : (l.extend steps).suffixResolved := by
  cases l with
  | path => trivial
  | cover a t ss _ =>
    intro mem
    rcases List.mem_append.mp mem with mem | mem
    · exact hl mem
    · exact nd mem

theorem selects_of_selected {l : Loc Ty} {x : Sel} (h : Selected tc val now act G l x)
    (suffix : l.suffixResolved) : l.selectsUnder tc val now act G x := by
  have nd : .deref ∉ l.known.steps := fun m => h.resolved _ m rfl
  refine ⟨by simpa [RPlace.hasDeref] using nd, h.holds, ?_⟩
  cases l with
  | path => trivial
  | cover a t suf _ => exact ⟨suffix, h.mapped⟩

/-! ## Depth and the two ancestry tests -/

/-- No place `x` selects is strictly above one `y` selects, or at or above its
base, outside the value of a frozen object. -/
def NoProper (x y : Sel) : Prop :=
  (∀ w ∈ x.places, ∀ z ∈ y.places, (machineRel.properPrefix w z && !w.root.isFrozen) = false) ∧ x.missesBase y

/-- The same with the places themselves. -/
def NoPrefix (x y : Sel) : Prop :=
  (∀ w ∈ x.places, ∀ z ∈ y.places, w.strikes z = false) ∧ x.missesBase y

theorem noProper (h : x.beside y) : NoProper x y :=
  ⟨fun w hw z hz => (ov_no_prefix_of_clear (h.1 w hw z hz)).1, h.2.1⟩

theorem noPrefix (h : x.beside y) : NoPrefix x y :=
  ⟨fun w hw z hz => (ov_no_prefix_of_clear (h.1 w hw z hz)).2, h.2.1⟩

theorem noPrefix_depth (sx : SibsO (some x)) (sy : SibsO (some y))
    (lt : y.pathDepth < x.pathDepth) : NoPrefix x y := by
  refine ⟨?_, fun _ hw b hb => ov_outside (ov_base_of_depth sx (Nat.le_of_lt lt) hw b hb)⟩
  intro w hw z hz
  apply ov_outside
  apply ov_no_cover
  rw [ov_place_depth sx hw, ov_place_depth sy hz]
  exact lt

theorem noProper_depth (sx : SibsO (some x)) (sy : SibsO (some y))
    (le : y.pathDepth ≤ x.pathDepth) : NoProper x y := by
  refine ⟨?_, fun _ hw b hb => ov_outside (ov_base_of_depth sx le hw b hb)⟩
  intro w hw z hz
  apply ov_outside
  simp [machineRel, ov_place_depth sx hw, ov_place_depth sy hz, Nat.not_lt.mpr le]

/-- Where each place `x` selects outside every frozen value meets only places
of frozen values in `y`, none is above one of them. -/
theorem noAbove (h : ∀ w ∈ x.places, w.root.isFrozen = false →
    (∀ z ∈ y.places, z.root.isFrozen = true) ∧ ∀ b ∈ y.base?, b.root.isFrozen = true) :
    NoProper x y ∧ NoPrefix x y := by
  have far {w z : Place} (nf : w.root.isFrozen = false) (hz : z.root.isFrozen = true) : w.overlaps z = false :=
    ov_overlaps_of_root fun e => by rw [e, hz] at nf; cases nf
  have base : x.missesBase y := fun w hw b hb =>
    ov_outside_of fun nf => (ov_no_prefix_of_apart (far nf ((h w hw nf).2 b hb))).2
  exact ⟨⟨fun w hw z hz => ov_outside_of fun nf => (ov_no_prefix_of_apart (far nf ((h w hw nf).1 z hz))).1, base⟩,
    ⟨fun w hw z hz => ov_outside_of fun nf => (ov_no_prefix_of_apart (far nf ((h w hw nf).1 z hz))).2, base⟩⟩

/-- Where one of two selections lies in a frozen value, the first is above
nothing of the second. -/
theorem noAbove_frozen (sx : SibsO (some x)) (sy : SibsO (some y)) (h : x.inFrozen = true ∨ y.inFrozen = true) :
    NoProper x y ∧ NoPrefix x y := by
  refine noAbove fun w hw nf => ?_
  have fy := h.resolve_left fun fx => by
    rw [ov_place_frozen sx hw, fx] at nf
    cases nf
  exact ⟨fun z hz => (ov_place_frozen sy hz).trans fy, fun b hb => (ov_base_frozen hb).trans fy⟩

theorem prefix_depth (hwf : rangesWellFormed now = true) (hu : SibsO (some u))
    (hd : .deref ∉ s) (hp : t <+: s)
    (hx : s.foldl (ovStep tc val now) (some u) = some x)
    (hy : t.foldl (ovStep tc val now) (some u) = some y) (nf : x.inFrozen = false) :
    y.pathDepth ≤ x.pathDepth := by
  obtain ⟨ss, he⟩ := hp
  rw [← he, List.foldl_append, hy] at hx
  rw [← he, List.mem_append, not_or] at hd
  have sy := ov_sibs_fold (tc := tc) (val := val) hwf t hu
  rw [hy] at sy
  obtain ⟨_, n, _, len⟩ := ov_suffixDepth hwf sy hd.2 hx nf
  omega

theorem capture_sibs {x walk : Sel} (h : x.IsPrefix walk) (hs : SibsO (some walk)) : SibsO (some x) := by
  cases x with
  | one => trivial
  | elems b xs =>
    cases walk with
    | one => contradiction
    | elems c ys =>
      have members := h.places_subset
      obtain ⟨rfl, _⟩ := h
      exact fun q hq => hs q (members hq)

theorem capture_depth {x walk : Sel} (h : x.IsPrefix walk) : x.pathDepth = walk.pathDepth := by
  cases x <;> cases walk <;> simp_all [Sel.IsPrefix, Sel.pathDepth]

theorem capture_side {x walk : Sel} (h : x.IsPrefix walk) : x.inFrozen = walk.inFrozen := by
  cases x <;> cases walk <;> simp_all [Sel.IsPrefix, Sel.inFrozen, Sel.storage]

theorem Selected.origin (h : Selected tc val now act G (.path p) x) :
    ∃ z walk, rootSel now act p.root = some z ∧
      p.steps.foldl (ovStep tc val now) (some z) = some walk ∧ x.IsPrefix walk := by
  obtain ⟨walk, he, hp⟩ := h.exactPath
  rw [ov_conc_fold] at he
  cases hz : rootSel now act p.root with
  | none => rw [hz, ov_none] at he; contradiction
  | some z => exact ⟨z, walk, rfl, by rwa [hz] at he, Sel.matchesCapture_prefix hp⟩

omit [DecidableEq Ty] in
theorem Selected.noDeref (h : Selected tc val now act G (.path p) x) :
    .deref ∉ p.steps := fun ha => h.resolved _ ha rfl

theorem ordinary_root {r : SRoot} (hr : ∀ n, r ≠ .refParam n)
    (hu : rootSel now act r = some u) : u.pathDepth = 0 ∧ u.base?.isSome = false := by
  cases r with
  | refParam n => exact absurd rfl (hr n)
  | binding | constant => cases hu; exact ⟨rfl, rfl⟩
  | state =>
    simp only [rootSel] at hu
    split at hu
    · cases hu; exact ⟨rfl, rfl⟩
    · contradiction

/-- Non-parameter roots begin at depth zero, including two state names
for the same object. A common parameter may start at captured elements. -/
theorem origins {a b : SRoot} (hd : depthsUnknown a b = false)
    (hu : rootSel now act a = some u) (hv : rootSel now act b = some v) :
    u.pathDepth = v.pathDepth ∧ u.base?.isSome = v.base?.isSome ∧
      (u.base?.isSome = true → ∃ n, a = .refParam n) := by
  by_cases h : a = b
  · subst b
    have eq := Option.some.inj (hu.symm.trans hv)
    subst v
    refine ⟨rfl, rfl, ?_⟩
    intro he
    by_cases hn : ∃ n, a = .refParam n
    · exact hn
    have ho := ordinary_root (fun n eq => hn ⟨n, eq⟩) hu
    exact Bool.noConfusion (he.symm.trans ho.2)
  have left : ∀ n, a ≠ .refParam n := by
    intro n eq
    subst a
    cases b <;> simp_all [depthsUnknown]
  have right : ∀ n, b ≠ .refParam n := by
    intro n eq
    subst b
    cases a <;> simp_all [depthsUnknown]
  have ou := ordinary_root left hu
  have ov := ordinary_root right hv
  simp [ou.1, ou.2, ov.1, ov.2]

theorem Selected.sibs (h : Selected tc val now act G (.path p) x) (hwf : rangesWellFormed now = true) :
    SibsO (some x) := by
  obtain ⟨u, x', hu, ex, px⟩ := h.origin
  have start := (ov_root_sibs (act := act) hwf p.root).1
  rw [hu] at start
  have walk := ov_sibs_fold (tc := tc) (val := val) hwf p.steps start
  rw [ex] at walk
  exact capture_sibs px walk

theorem path_depth (f : Facts tc pr val entry now act)
    (hx : Selected tc val now act G (.path p) x) (hy : Selected tc val now act G (.path q) y)
    (hd : depthsUnknown p.root q.root = false) (fx : x.inFrozen = false) (fy : y.inFrozen = false) :
    SibsO (some x) ∧ SibsO (some y) ∧ (q.steps <+: p.steps → y.pathDepth ≤ x.pathDepth) ∧
    ∀ cmp : Nat → Nat → Bool, (∀ k m n, cmp (k + m) (k + n) = cmp m n) →
      pathDepthMayReach cmp p.root p.steps q.steps = false → cmp x.pathDepth y.pathDepth = false := by
  obtain ⟨u, x', hu, ex, px⟩ := hx.origin
  obtain ⟨v, y', hv, ey, py⟩ := hy.origin
  obtain ⟨offset, kind, param⟩ := origins hd hu hv
  have su := (ov_root_sibs (act := act) f.ranges p.root).1
  have sv := (ov_root_sibs (act := act) f.ranges q.root).1
  rw [hu] at su
  rw [hv] at sv
  rw [capture_side px] at fx
  rw [capture_side py] at fy
  obtain ⟨sx, m, hm, lx⟩ := ov_suffixDepth f.ranges su hx.noDeref ex fx
  obtain ⟨sy, n, hn, ly⟩ := ov_suffixDepth f.ranges sv hy.noDeref ey fy
  refine ⟨capture_sibs px sx, capture_sibs py sy, ?_, ?_⟩
  · intro hp
    rw [capture_depth px, capture_depth py]
    have full := ex
    obtain ⟨rest, hrest⟩ := hp
    rw [← hrest, List.foldl_append] at ex
    cases e : q.steps.foldl (ovStep tc val now) (some u) with
    | none => rw [e, ov_none] at ex; contradiction
    | some z =>
      have hdz : .deref ∉ q.steps := hy.noDeref
      have fz : z.inFrozen = false := by
        refine Bool.eq_false_iff.mpr fun frozen => ?_
        have sz := ov_sibs_fold (tc := tc) (val := val) f.ranges q.steps su
        rw [e] at sz ex
        have nd : .deref ∉ rest := fun h => hx.noDeref (hrest ▸ List.mem_append_right _ h)
        rw [ov_fold_frozen f.ranges sz nd ex (.inl frozen)] at fx
        cases fx
      obtain ⟨_, k, hk, lz⟩ := ov_suffixDepth f.ranges su hdz e fz
      rw [kind, hn] at hk
      have kn := Option.some.inj hk
      have le := prefix_depth f.ranges su hx.noDeref (show q.steps <+: p.steps from ⟨rest, hrest⟩)
        full e fx
      omega
  · intro cmp add fail
    rw [capture_depth px, capture_depth py, lx, ly, offset, add]
    rw [← kind] at hn
    obtain ⟨one, elems⟩ := Bool.or_eq_false_iff.mp fail
    cases h : u.base?.isSome with
    | false =>
      rw [h] at hm hn
      simpa [depthAt, hm, hn] using one
    | true =>
      obtain ⟨name, he⟩ := param h
      rw [h] at hm hn
      rw [he] at elems
      simpa [depthAt, hm, hn] using elems

theorem paths (f : Facts tc pr val entry now act)
    (hx : Selected tc val now act G (.path p) x) (hy : Selected tc val now act G (.path q) y) :
    (mayProperPrefix tc pr (.path p) (.path q) = false → NoProper x y) ∧
    (mayPrefixOrSelf tc pr (.path p) (.path q) = false → NoPrefix x y) ∧
    (overlapsLoc tc pr (.path p) (.path q) = false → x.beside y) := by
  have apart (h : (judge tc pr p q != .disjoint) = false) :=
    f.disjoint hx.cut hy.cut (by simpa [Loc.known] using h)
  have cut (h : (judge tc pr p { q with steps := takeLevels q.steps (levelsOf p.steps) } !=
      .disjoint) = false) : x.beside y :=
    f.disjoint (q := { q with steps := takeLevels q.steps (levelsOf p.steps) }) hx.cut
      ⟨.path q, hy.resolved, hy.holds, rfl, ov_cut_prefix _ _⟩ (by simpa [Loc.known] using h)
  refine ⟨?_, ?_, apart⟩
  · intro h
    simp only [mayProperPrefix] at h
    split at h
    · exact noProper (apart h)
    · rename_i hd
      by_cases frozen : x.inFrozen = true ∨ y.inFrozen = true
      · exact (noAbove_frozen (hx.sibs f.ranges) (hy.sibs f.ranges) frozen).1
      obtain ⟨fx, fy⟩ := not_or.mp frozen
      obtain ⟨sx, sy, ext, depth⟩ := path_depth f hx hy (by simpa using hd) (Bool.eq_false_iff.mpr fx)
        (Bool.eq_false_iff.mpr fy)
      by_cases hj : judge tc pr p { q with steps := takeLevels q.steps (levelsOf p.steps) } = .disjoint
      · exact noProper (cut (by simp [hj]))
      simp only [bne_iff_ne.mpr hj, Bool.and_true, Bool.or_eq_false_iff] at h
      apply noProper_depth sx sy
      by_cases hp : q.steps <+: p.steps
      · exact ext hp
      have hf := h.2
      have hpre : q.steps.isPrefixOf p.steps = false := by
        cases eq : q.steps.isPrefixOf p.steps with
        | false => rfl
        | true => exact absurd (List.isPrefixOf_iff_prefix.mp eq) hp
      rw [hpre, Bool.not_false, Bool.true_and] at hf
      simpa using depth (fun a b => decide (a < b)) (by intros; simp) (Bool.or_eq_false_iff.mp hf).1
  · intro h
    simp only [mayPrefixOrSelf] at h
    split at h
    · exact noPrefix (apart h)
    · rename_i hd
      by_cases frozen : x.inFrozen = true ∨ y.inFrozen = true
      · exact (noAbove_frozen (hx.sibs f.ranges) (hy.sibs f.ranges) frozen).2
      obtain ⟨fx, fy⟩ := not_or.mp frozen
      obtain ⟨sx, sy, _, depth⟩ := path_depth f hx hy (by simpa using hd) (Bool.eq_false_iff.mpr fx)
        (Bool.eq_false_iff.mpr fy)
      by_cases hj : judge tc pr p { q with steps := takeLevels q.steps (levelsOf p.steps) } = .disjoint
      · exact noPrefix (cut (by simp [hj]))
      simp only [bne_iff_ne.mpr hj, Bool.and_true, Bool.or_eq_false_iff] at h
      exact noPrefix_depth sx sy (by simpa using depth (fun a b => decide (a ≤ b)) (by intros; simp) h.2)

/-! ## Covers and the filled part of a window -/

def Compares (tc : TypeCells Ty) (pr : Query Ty → Bool) (l r : Loc Ty) (x y : Sel) : Prop :=
  (mayProperPrefix tc pr l r = false → NoProper x y) ∧
  (mayPrefixOrSelf tc pr l r = false → NoPrefix x y) ∧
  (overlapsLoc tc pr l r = false → x.beside y)

theorem sameTarget (f : Facts tc pr val entry now act) {id : Nat × String} {crossed crossed' : PathCrossings}
    (hx : Selected tc val now act G (.cover p id s crossed) x)
    (hy : Selected tc val now act G (.cover q id t crossed') y) :
    Compares tc pr (.cover p id s crossed) (.cover q id t crossed') x y := by
  obtain ⟨z, hz, wf, x', ex, mx⟩ := hx.mapped
  obtain ⟨z', hz', _, y', ey, my⟩ := hy.mapped
  have px := Sel.matchesCapture_prefix mx
  have py := Sel.matchesCapture_prefix my
  have eq := Option.some.inj (hz'.symm.trans hz)
  subst z'
  have sx := shaped ex
  have sy := shaped ey
  have pref := suffixJudgmentAtAccess Ty tc pr val entry now act z x' y' p q id s t crossed crossed'
    f.cells f.ranges f.answers wf sx sy ex ey
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact ⟨fun w hw u hu => (pref.1 h w (px.places_subset hw)).1 u (py.places_subset hu),
      fun w hw b hb => (pref.1 h w (px.places_subset hw)).2 b (py.base_eq ▸ hb)⟩
  · intro h
    exact ⟨fun w hw u hu => (pref.2.1 h w (px.places_subset hw)).1 u (py.places_subset hu),
      fun w hw b hb => (pref.2.1 h w (px.places_subset hw)).2 b (py.base_eq ▸ hb)⟩
  intro h
  have hj : judgeSteps tc pr p s t true = .disjoint := by simpa [overlapsLoc, judgeLoc] using h
  have start : SibsO (some z) ∧ NodupO (some z) := by
    cases z with
    | one => exact ⟨trivial, trivial⟩
    | elems b es => exact ov_range_ok (r := b.root) (keys := []) wf
  obtain ⟨ax, ox⟩ := ov_stepsFrom ex sx
  obtain ⟨ay, oy⟩ := ov_stepsFrom ey sy
  have both := ov_besideFrom f.cells f.answers f.ranges hj start.1 (fun _ => start.2) ox oy
  rw [ax, ay] at both
  have apart := beside_of_walk both
  exact ⟨fun w hw u hu => apart.1 w (px.places_subset hw) u (py.places_subset hu),
    fun w hw b hb => apart.2.1 w (px.places_subset hw) b (py.base_eq ▸ hb),
    fun u hu b hb => apart.2.2 u (py.places_subset hu) b (px.base_eq ▸ hb)⟩

/-! ## Pairs the judgment leaves equal or disjoint -/

/-- Where OWN-7's judgment of two locations is neither an overlap nor
disjoint, their steps alone show them equal or disjoint. -/
theorem equalOrDisjoint_of_judge (h : judgeLoc tc pr l r ≠ .overlap) (hd : judgeLoc tc pr l r ≠ .disjoint) :
    equalOrDisjointLoc l r = true := by
  have one : judgeLoc tc pr l r = .same ∨ judgeLoc tc pr l r = .sameOrDisjoint := by
    cases e : judgeLoc tc pr l r with
    | same => exact .inl rfl
    | sameOrDisjoint => exact .inr rfl
    | disjoint => exact absurd e hd
    | overlap => exact absurd e h
  have mixed {b : Bool} (e : (if b = true then PathVerdict.disjoint else .overlap) = .same ∨
      (if b = true then PathVerdict.disjoint else .overlap) = .sameOrDisjoint) : False := by
    cases b <;> simp at e
  cases l with
  | path p =>
    cases r with
    | cover q id t _ => exact (mixed one).elim
    | path q =>
      change judge tc pr p q = .same ∨ judge tc pr p q = .sameOrDisjoint at one
      unfold judge at one
      by_cases eq : (p.root == q.root) = true
      · rw [ite_eq_left eq] at one
        exact Bool.and_eq_true_iff.mpr ⟨eq, ov_transparent_steps _ _ _ _ one⟩
      · rw [ite_eq_right eq] at one
        by_cases far : rootsApartFor p q = true
        · rw [ite_eq_left far] at one
          simp at one
        · rw [ite_eq_right far] at one
          exact (mixed one).elim
  | cover p i s crossed =>
    cases r with
    | path q => exact (mixed one).elim
    | cover q j t crossed' =>
      by_cases eq : i = j
      · subst j
        have steps : judgeSteps tc pr p s t true = .same ∨ judgeSteps tc pr p s t true = .sameOrDisjoint := by
          simpa [judgeLoc] using one
        simpa [equalOrDisjointLoc] using ov_transparent_steps _ _ _ _ steps
      · have other : judgeLoc tc pr (.cover p i s crossed) (.cover q j t crossed') =
            if separatedBefore tc pr p q = true then .disjoint else .overlap := by
          simp [judgeLoc, eq]
        rw [other] at one
        exact (mixed one).elim

/-- Where OWN-7's verdict on two targets of an exchange is no overlap, each
place one selects is a place the other selects or overlaps none of them. The
comparison `apart` answers a disjoint pair; any other walks both suffixes from
one selection. -/
theorem equalOrApart (apart : overlapsLoc tc pr l r = false → x.beside y)
    (hwf : rangesWellFormed now = true)
    (hx : Selected tc val now act G l x) (hy : Selected tc val now act G r y)
    (h : exchangeVerdict tc pr l r ≠ .overlap) : EqOrApart (some x) (some y) := by
  by_cases hd : judgeLoc tc pr l r = .disjoint
  · have b := apart (by simp [overlapsLoc, hd])
    exact fun w hw z hz => .inr (b.1 w hw z hz)
  have shape : equalOrDisjointLoc l r = true := by
    by_cases e : judgeLoc tc pr l r = .overlap
    · cases steps : equalOrDisjointLoc l r with
      | true => rfl
      | false => exact (h (by simp [exchangeVerdict, e, steps])).elim
    · exact equalOrDisjoint_of_judge e hd
  cases l with
  | path p =>
    cases r with
    | cover q id t _ => simp [equalOrDisjointLoc] at shape
    | path q =>
      obtain ⟨u, x', hu, ex, px⟩ := hx.origin
      obtain ⟨v, y', hv, ey, py⟩ := hy.origin
      simp only [equalOrDisjointLoc, equalOrDisjoint, Bool.and_eq_true, beq_iff_eq] at shape
      rw [← shape.1, hu] at hv
      have eq := Option.some.inj hv
      subst v
      have start := (ov_root_sibs (act := act) hwf p.root).1
      rw [hu] at start
      have both := ov_walk_equalFrom (tc := tc) (val := val) hwf p.steps q.steps _ _ shape.2
        (.inl ⟨rfl, start⟩)
      rw [ex, ey] at both
      exact fun w hw z hz => both w (px.places_subset hw) z (py.places_subset hz)
  | cover p i s _ =>
    cases r with
    | path q => simp [equalOrDisjointLoc] at shape
    | cover q j t _ =>
      simp only [equalOrDisjointLoc, Bool.and_eq_true, beq_iff_eq] at shape
      obtain ⟨eq, steps⟩ := shape
      subst j
      obtain ⟨z, hz, wf, x', ex, mx⟩ := hx.mapped
      obtain ⟨z', hz', _, y', ey, my⟩ := hy.mapped
      have px := Sel.matchesCapture_prefix mx
      have py := Sel.matchesCapture_prefix my
      have same := Option.some.inj (hz'.symm.trans hz)
      subst z'
      have start : SibsO (some z) := by
        cases z with
        | one => exact trivial
        | elems b es => exact (ov_range_ok (r := b.root) (keys := []) wf).1
      have both := ov_walk_equalFrom (tc := tc) (val := val) hwf s t _ _ steps (.inl ⟨rfl, start⟩)
      rw [(ov_stepsFrom ex (shaped ex)).1, (ov_stepsFrom ey (shaped ey)).1] at both
      exact fun w hw z hz => both w (px.places_subset hw) z (py.places_subset hz)

omit [DecidableEq Ty] in
/-- A place equal to or apart from every place `z` selects, where `z` selects
a place at or below what `y` selects, is no proper prefix of a place of `y`
and covers no base of `y`: it would be above a place of `z`. A place of `x`
may still be another element of the range `y` than the one `z` goes through.
Where `z` is the length of a map's entries `y`, the part that holds the
elements would be apart from it, so no place of `x` may be that part. -/
theorem noProper_of_reached {x y z : Sel} (sibs : SibsO (some y))
    (notSlots : ∀ w ∈ x.places, ∀ b ∈ y.base?, w ≠ b.below [Layout.slots])
    (below : EnclosesIn now (some y) z.places z.base?) (reached : z.places ≠ [])
    (outside : ∀ u ∈ z.places, u.root.isFrozen = false)
    (each : EqOrApart (some x) (some z)) : NoProper x y := by
  obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ reached
  obtain ⟨t, ht, htu⟩ := below.outside.1 u hu (outside u hu)
  obtain ⟨root, le⟩ := ov_covers_iff.mp htu
  have strict : ∀ w ∈ x.places, w.root.isFrozen = false → w.root = u.root → w.path <+: u.path →
      ¬ w.path.length < u.path.length := by
    intro w hw nf rw' pre lt
    rcases each w hw u hu with eq | apart
    · rw [eq] at lt
      exact Nat.lt_irrefl _ lt
    · have no := (ov_no_prefix_of_apart (ov_unfrozen nf apart)).2
      rw [ov_covers_iff.mpr ⟨rw'.symm, pre⟩] at no
      cases no
  have proper {w q : Place} (e : machineRel.properPrefix w q = true) :
      w.root = q.root ∧ w.path.length < q.path.length ∧ w.path <+: q.path := by
    simp only [machineRel, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      List.isPrefixOf_iff_prefix] at e
    exact ⟨e.1.1, e.1.2, e.2⟩
  cases y with
  | one q =>
    have tq : t = q := ov_cell_one.mp ht
    subst tq
    refine ⟨fun w hw a ha => ?_, fun w hw b hb => by cases hb⟩
    have eq : a = t := ov_mem_one.mp ha
    subst eq
    refine ov_outside_of fun nf => ?_
    cases e : machineRel.properPrefix w a with
    | false => rfl
    | true =>
      obtain ⟨r, lt, pre⟩ := proper e
      exact absurd (Nat.lt_of_lt_of_le lt le.length_le)
        (strict w hw nf (r.trans root.symm) (ov_prefix_trans pre le))
  | elems b es =>
    obtain ⟨i, k, rfl⟩ : ∃ i k, t = b.below [i, k] := by
      rcases ov_cell_elems.mp ht with ht | ⟨_, n, eq⟩
      · obtain ⟨k, eq⟩ := sibs t ht
        exact ⟨_, k, eq⟩
      · exact ⟨_, n, eq⟩
    have part : b.path ++ [i] <+: u.path := by
      refine ov_prefix_trans ⟨[k], ?_⟩ le
      simp [Place.below]
    have deep : b.path.length + 2 ≤ u.path.length := by
      have := le.length_le
      simpa [Place.below] using this
    have at' : u.root = b.root := root
    refine ⟨fun w hw a ha => ?_, fun w hw c hc => ?_⟩
    · obtain ⟨k', rfl⟩ := sibs a ha
      refine ov_outside_of fun nf => ?_
      cases e : machineRel.properPrefix w (b.below [Layout.slots, k']) with
      | false => rfl
      | true =>
        obtain ⟨r, lt, pre⟩ := proper e
        have short : w.path.length < b.path.length + 2 := by simpa [Place.below] using lt
        have under : w.path <+: b.path ++ [Layout.slots] := by
          refine List.prefix_of_prefix_length_le pre ⟨[k'], by simp [Place.below]⟩ ?_
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        have above : w.path <+: b.path := by
          refine List.prefix_of_prefix_length_le under (List.prefix_append _ _) ?_
          refine Nat.not_lt.mp fun long => notSlots w hw b rfl ?_
          have full : w.path = b.path ++ [Layout.slots] :=
            under.eq_of_length (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
          obtain ⟨wr, wp⟩ := w
          have rr : wr = b.root := r
          have pp : wp = b.path ++ [Layout.slots] := full
          rw [rr, pp]
          rfl
        exact absurd (Nat.lt_of_lt_of_le short deep)
          (strict w hw nf (r.trans at'.symm) (ov_prefix_trans (ov_prefix_trans above (List.prefix_append _ _)) part))
    · have eq : b = c := Option.some.inj hc
      subst eq
      refine ov_outside_of fun nf => ?_
      cases e : w.covers b with
      | false => rfl
      | true =>
        obtain ⟨r, pre⟩ := ov_covers_iff.mp e
        have short := pre.length_le
        exact absurd (by omega : w.path.length < u.path.length)
          (strict w hw nf (r.symm.trans at'.symm)
            (ov_prefix_trans (ov_prefix_trans pre (List.prefix_append _ _)) part))

/-- A cover's target is at or below the place its anchor selects. Where a
path's steps start the anchor's, that place is no higher in storage than what
the path selects, and it is lower where the machine depths say so. Where either
lies in a frozen value, the target is above nothing the path selects. -/
theorem anchor_above (f : Facts tc pr val entry now act) {i : Nat × String} {crossed : PathCrossings}
    (hx : Selected tc val now act G (.cover p i s crossed) x) (hy : Selected tc val now act G (.path q) y)
    (root : p.root = q.root) (hp : q.steps <+: p.steps) :
    (NoProper x y ∧ NoPrefix x y) ∨ ∃ u, Encloses (some u) x.places x.base? ∧ SibsO (some u) ∧ SibsO (some y) ∧
      y.pathDepth ≤ u.pathDepth ∧
      (pathDepthMayReach (fun m n => decide (m ≤ n)) p.root p.steps q.steps = false →
        y.pathDepth < u.pathDepth) := by
  have en := cover_iff.mp (Bool.and_eq_true_iff.mp hx.holds).1
  obtain ⟨u, hu⟩ := present en
  rw [hu] at en
  rw [ov_conc_fold] at hu
  obtain ⟨z, y', hz, ey, py⟩ := hy.origin
  rw [root, hz] at hu
  have sz := (ov_root_sibs (act := act) f.ranges q.root).1
  rw [hz] at sz
  have hd : .deref ∉ p.steps := fun h => hx.resolved _ h rfl
  have su := ov_sibs_fold (tc := tc) (val := val) f.ranges p.steps sz
  rw [hu] at su
  by_cases frozen : u.inFrozen = true ∨ y.inFrozen = true
  · refine .inl (noAbove fun w hw nf => ?_)
    have fy := frozen.resolve_left fun fu => by
      obtain ⟨a, ha, cover⟩ := en.outside.1 w hw nf
      rw [ov_frozen_covers cover, ov_cell_frozen su ha, fu] at nf
      cases nf
    exact ⟨fun z hz => (ov_place_frozen (hy.sibs f.ranges) hz).trans fy, fun b hb => (ov_base_frozen hb).trans fy⟩
  obtain ⟨fu, fy⟩ := not_or.mp frozen
  have fu := Bool.eq_false_iff.mpr fu
  have fy := Bool.eq_false_iff.mpr fy
  rw [capture_side py] at fy
  obtain ⟨_, m, hm, lu⟩ := ov_suffixDepth f.ranges sz hd hu fu
  obtain ⟨sy, n, hn, ly⟩ := ov_suffixDepth f.ranges sz hy.noDeref ey fy
  refine .inr ⟨u, en.outside, su, capture_sibs py sy, ?_, ?_⟩
  · rw [capture_depth py]
    exact prefix_depth f.ranges sz hd hp hu ey fu
  · intro fail
    obtain ⟨one, elems⟩ := Bool.or_eq_false_iff.mp fail
    rw [capture_depth py, lu, ly]
    have lt : ¬ m ≤ n := by
      cases h : z.base?.isSome with
      | false =>
        rw [h] at hm hn
        simpa [depthAt, hm, hn] using one
      | true =>
        obtain ⟨_, _, param⟩ := origins (depthsUnknown_self q.root) hz hz
        obtain ⟨name, he⟩ := param h
        rw [h] at hm hn
        rw [root, he] at elems
        simpa [depthAt, hm, hn] using elems
    omega

/-- The places an anchor selects or reaches for lengths lie no higher than what
the path selects, so neither does anything below them. -/
theorem noProper_anchor (su : SibsO (some u)) (sy : SibsO (some y)) (le : y.pathDepth ≤ u.pathDepth)
    (hx : Encloses (some u) x.places x.base?) : NoProper x y := by
  have deep : ∀ w ∈ x.places, w.root.isFrozen = false → y.pathDepth ≤ w.path.length := by
    intro w hw nf
    obtain ⟨a, ha, haw⟩ := hx.1 w hw nf
    have := (ov_covers_iff.mp haw).2.length_le
    rw [ov_cell_depth su ha] at this
    exact Nat.le_trans le this
  refine ⟨fun w hw z hz => ?_, fun w hw b hb => ?_⟩
  · refine ov_outside_of fun nf => ?_
    simp [machineRel, ov_place_depth sy hz, Nat.not_lt.mpr (deep w hw nf)]
  · cases y with
    | one => cases hb
    | elems c es =>
      cases hb
      refine ov_outside_of fun nf => ?_
      apply ov_no_cover
      have := deep w hw nf
      simp only [Sel.pathDepth] at this
      omega

theorem noPrefix_anchor (su : SibsO (some u)) (sy : SibsO (some y)) (lt : y.pathDepth < u.pathDepth)
    (hx : Encloses (some u) x.places x.base?) : NoPrefix x y := by
  refine ⟨fun w hw z hz => ?_, (noProper_anchor su sy (Nat.le_of_lt lt) hx).2⟩
  refine ov_outside_of fun nf => ?_
  obtain ⟨a, ha, haw⟩ := hx.1 w hw nf
  have := (ov_covers_iff.mp haw).2.length_le
  rw [ov_cell_depth su ha] at this
  apply ov_no_cover
  rw [ov_place_depth sy hz]
  exact Nat.lt_of_lt_of_le lt this

theorem compare (f : Facts tc pr val entry now act)
    (hx : Selected tc val now act G l x) (hy : Selected tc val now act G r y) :
    Compares tc pr l r x y := by
  cases l with
  | path p =>
    cases r with
    | path q => exact paths f hx hy
    | cover q id t crossed =>
      have sep (h : overlapsLoc tc pr (.path p) (.cover q id t crossed) = false) : x.beside y := by
        apply swap
        apply hy.apartBefore hx f
        by_cases he : separatedBefore tc pr q p = true
        · exact he
        · simp [overlapsLoc, judgeLoc, he] at h
      exact ⟨fun h => noProper (sep h), fun h => noPrefix (sep h), sep⟩
  | cover p i s crossed =>
    cases r with
    | path q =>
      have sep (h : overlapsLoc tc pr (.cover p i s crossed) (.path q) = false) : x.beside y := by
        apply hx.apartBefore hy f
        by_cases he : separatedBefore tc pr p q = true
        · exact he
        · simp [overlapsLoc, judgeLoc, he] at h
      have either {b : Bool} (h : (b && overlapsLoc tc pr (.cover p i s crossed) (.path q)) = false) :
          b = false ∨ x.beside y := by
        cases b with
        | false => exact .inl rfl
        | true => exact .inr (sep h)
      refine ⟨fun h => ?_, fun h => ?_, sep⟩
      · have h' : (!(p.root == q.root && q.steps.isPrefixOf p.steps) &&
            overlapsLoc tc pr (.cover p i s crossed) (.path q)) = false := h
        rcases either h' with hc | hs
        · simp only [Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq, List.isPrefixOf_iff_prefix] at hc
          rcases anchor_above f hx hy hc.1 hc.2 with none_ | ⟨u, en, su, sy, le, _⟩
          · exact none_.1
          · exact noProper_anchor su sy le en
        · exact noProper hs
      · have h' : (!(p.root == q.root && q.steps.isPrefixOf p.steps && !p.hasDeref &&
              decide (levelsOf q.steps < levelsOf p.steps) &&
              !pathDepthMayReach (fun m n => decide (m ≤ n)) p.root p.steps q.steps) &&
            overlapsLoc tc pr (.cover p i s crossed) (.path q)) = false := h
        rcases either h' with hc | hs
        · simp only [Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq, List.isPrefixOf_iff_prefix] at hc
          rcases anchor_above f hx hy hc.1.1.1.1 hc.1.1.1.2 with none_ | ⟨u, en, su, sy, _, lt⟩
          · exact none_.2
          · exact noPrefix_anchor su sy (lt (by simpa only [Bool.not_eq_true'] using hc.2)) en
        · exact noPrefix hs
    | cover q j t _ =>
      by_cases eq : i = j
      · subst j
        exact sameTarget f hx hy
      refine ⟨by simp [mayProperPrefix, eq], by simp [mayPrefixOrSelf, eq], ?_⟩
      intro h
      apply hx.apartBefore hy f
      by_cases he : separatedBefore tc pr p q = true
      · exact he
      · simp [overlapsLoc, judgeLoc, eq, he] at h

/-- An entry covering a path names a prefix of it. -/
theorem covered_prefix {c : Ctx Ty} {name : String} {w : Bool}
    {p : RPlace Ty} {e : RowEntry} (cover : entryCovers c.tc c.proves name w p e = true) :
    e.path.place = p.take (e.path.place (Ty := Ty)).steps.length ∧
      (e.path.place (Ty := Ty)).steps.length ≤ p.steps.length := by
  simp only [entryCovers, Bool.and_eq_true, decide_eq_true_eq] at cover
  exact ⟨ov_judge_same (beq_iff_eq.mp cover.2), cover.1.2⟩

omit [DecidableEq Ty] in
/-- What two covering entries select where the caller compared them. -/
theorem compared_places {tc : TypeCells Ty} {val : Valuation} {entry : Store}
    {act : ActId} {r s : RPlace Ty} (h : coveringPathsApart tc val entry act r s = true) :
    ∃ u v, concretize tc val entry act r = some u ∧ concretize tc val entry act s = some v ∧
      (Query.apart r s).holds tc val entry act = true ∧
      clearOfLength tc val entry act r s = true ∧ clearOfLength tc val entry act s r = true := by
  simp only [coveringPathsApart, Bool.and_eq_true] at h
  cases hr : concretize tc val entry act r with
  | none => simp [hr] at h
  | some u =>
    cases hs : concretize tc val entry act s with
    | none => simp [hs] at h
    | some v => exact ⟨u, v, rfl, rfl, h.1.2, h.2⟩

/-- An entry's path that takes the length of selected elements a reference
parameter was passed, `es` among them. -/
def LengthEntry (entry : Store) (act : ActId) (r : RPlace Ty) (es : List Place) : Prop :=
  ∃ b full m ss, rootSel entry act r.root = some (.elems b full) ∧ r.steps = .measure m :: ss ∧
    ∀ z ∈ es, z ∈ full

omit [DecidableEq Ty] in
/-- What a covering entry reaches lies strictly above none of the elements whose
length the other takes. -/
theorem clear_length {tc : TypeCells Ty} {val : Valuation} {entry : Store} {act : ActId}
    {r s : RPlace Ty} {u : Sel} {es : List Place} (clear : clearOfLength tc val entry act r s = true)
    (hu : concretize tc val entry act r = some u) (len : LengthEntry entry act s es) :
    ∀ w ∈ u.reach, ∀ z ∈ es, machineRel.properPrefix w z = false := by
  obtain ⟨b, full, m, ss, root, steps, sub⟩ := len
  intro w hw z hz
  unfold clearOfLength at clear
  rw [root, steps, hu] at clear
  have one := List.all_eq_true.mp (List.all_eq_true.mp
    (show (u.reach.all fun w => full.all fun z => !machineRel.properPrefix w z) = true from clear) w hw) z (sub z hz)
  simpa using one

/-- One step or more of an effect path selects one place. -/
theorem rowReach_single : ∀ (steps : List RowStep) (o : Option Sel) (v : Sel), steps ≠ [] →
    rowReach steps o = some v → ∃ q, v = .one q
  | [], _, _, ne, _ => absurd rfl ne
  | [_], some (.one _), _, _, h => ⟨_, (Option.some.inj h).symm⟩
  | [.field _], some (.elems _ _), _, _, h => by cases h
  | [.payload _ _], some (.elems _ _), _, _, h => by cases h
  | [.measure m], some (.elems b es), v, _, h => by
    change (if m == Layout.len && b.keyed then some (Sel.one (b.below [Layout.lengths, es.length])) else none) =
      some v at h
    split at h
    · exact ⟨_, (Option.some.inj h).symm⟩
    · cases h
  | [_], none, _, _, h => by cases h
  | _ :: b :: ss, _, _, _, h => rowReach_single (b :: ss) _ _ (List.cons_ne_nil _ _) h

omit [DecidableEq Ty] in
/-- Where nothing `u` reaches is above what `y` selects, neither is anything
below it. -/
theorem noProper_under (h : ∀ a ∈ u.reach, NoProper (.one a) y) (hx : Encloses (some u) x.places x.base?) :
    NoProper x y := by
  have here (a : Place) : a ∈ (Sel.one a).places := by simp [Sel.places]
  refine ⟨fun w hw z hz => ?_, fun w hw b hb => ?_⟩
  · refine ov_outside_of fun nf => ?_
    obtain ⟨a, ha, haw⟩ := reach_under hx w (Sel.places_reach hw) nf
    obtain ⟨root, le⟩ := ov_covers_iff.mp haw
    cases e : machineRel.properPrefix w z with
    | false => rfl
    | true =>
      simp only [machineRel, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
        List.isPrefixOf_iff_prefix] at e
      have yes : machineRel.properPrefix a z = true := by
        simp only [machineRel, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
          List.isPrefixOf_iff_prefix]
        exact ⟨⟨root.symm.trans e.1.1, Nat.lt_of_le_of_lt le.length_le e.1.2⟩, ov_prefix_trans le e.2⟩
      exact yes.symm.trans
        (ov_unfrozen (by rw [← ov_frozen_covers haw]; exact nf) ((h a ha).1 a (here a) z hz))
  · refine ov_outside_of fun nf => ov_unfrozen nf ?_
    obtain ⟨a, ha, haw⟩ := reach_under hx w (Sel.places_reach hw) nf
    exact ov_strikes_under ((h a ha).2 a (here a) b hb) haw

/-- An effect path selects at an access what it selected on entry: it reads
only the reference its parameter was passed. -/
theorem rowPath_now (e : RowPath) (roots : ∀ name, rootSel now act (.refParam name) =
    rootSel entry act (.refParam name)) :
    concretize tc val now act (e.place (Ty := Ty)) = concretize tc val entry act e.place := by
  rw [ov_conc_fold, ov_conc_fold]
  show (e.steps.map RowStep.toStepR).foldl (ovStep tc val now) (rootSel now act (.refParam e.param)) =
    (e.steps.map RowStep.toStepR).foldl (ovStep tc val entry) (rootSel entry act (.refParam e.param))
  rw [fold_rowSteps, fold_rowSteps, roots]

omit [DecidableEq Ty] in
/-- An entry that covers a path starts where the path does and goes no
further. -/
theorem covered_steps {e : RowEntry} (path : e.path.place = p.take (e.path.place (Ty := Ty)).steps.length) :
    (e.path.place (Ty := Ty)).root = p.root ∧ (e.path.place (Ty := Ty)).steps <+: p.steps := by
  have root := congrArg RPlace.root path
  have steps := congrArg RPlace.steps path
  refine ⟨root, ?_⟩
  rw [steps]
  exact List.take_prefix _ _

/-- Where entry `f` covers a path `g` at or below `t`, and `x` lies under a
selection the entry's place was compared with, `x` is above nothing `t`
selects: a place above `t` is above the entry's place, which the comparison
excludes [EFF-5]. -/
theorem covered_noProper {t g : RPlace Ty} {f : RowEntry} {name : String} {b : Bool}
    (facts : Facts c.tc c.proves val entry now act)
    (roots : ∀ name, rootSel now act (.refParam name) = rootSel entry act (.refParam name))
    (hy : Selected c.tc val now act G (.path t) y) (rootT : t.root = g.root) (pre : t.steps <+: g.steps)
    (coverG : entryCovers c.tc c.proves name b g f = true) {r : RPlace Ty}
    (entryU : concretize c.tc val entry act r = some u) (hv : concretize c.tc val entry act f.path.place = some v)
    (beside : u.Apart v) (clear : clearOfLength c.tc val entry act r f.path.place = true)
    (underU : Encloses (some u) x.places x.base?) : NoProper x y := by
  have hv := (rowPath_now (tc := c.tc) (val := val) f.path roots).trans hv
  have aboveG := covered_steps (covered_prefix coverG).1
  have rootF : (f.path.place (Ty := Ty)).root = t.root := aboveG.1.trans rootT.symm
  by_cases short : (f.path.place (Ty := Ty)).steps.length ≤ t.steps.length
  · have cutY : Cut c.tc val now act f.path.place y :=
      ⟨.path t, hy.resolved, hy.holds, rootF, List.prefix_of_prefix_length_le aboveG.2 pre short⟩
    have underV := cutY.facts.2.1.outside
    rw [hv] at underV
    exact noProper (beside_under beside underU underV)
  obtain ⟨rest, split⟩ := List.prefix_of_prefix_length_le pre aboveG.2 (by omega)
  obtain ⟨walk, hwalk, capture⟩ := hy.exactPath
  have same : f.path.place = (⟨t.root, t.steps ++ rest⟩ : RPlace Ty) :=
    congr (congrArg RPlace.mk rootF) split.symm
  have last := hv
  rw [same, ov_conc_append] at last
  rw [show concretize c.tc val now act ⟨t.root, t.steps⟩ = some walk from hwalk] at last
  have nd : ∀ s ∈ rest, s ≠ .deref := by
    intro s hs eq
    have mem : s ∈ (f.path.place (Ty := Ty)).steps := by
      rw [← split]
      exact List.mem_append_right _ hs
    obtain ⟨step, _, made⟩ := List.mem_map.mp (show s ∈ f.path.steps.map RowStep.toStepR from mem)
    rw [eq] at made
    cases step <;> cases made
  have some' : rest ≠ [] := by
    intro none
    apply short
    rw [← split, none, List.append_nil]
    exact Nat.le_refl _
  obtain ⟨q, rfl⟩ : ∃ q, v = .one q := by
    have all : t.steps ++ rest = f.path.steps.map RowStep.toStepR := split
    have back : rest = (f.path.steps.drop t.steps.length).map RowStep.toStepR := by
      rw [List.map_drop, ← all, List.drop_left]
    have tail := last
    rw [back, fold_rowSteps] at tail
    exact rowReach_single _ _ _ (fun none => some' (by rw [back, none]; rfl)) tail
  obtain ⟨z, _, hz, _, _⟩ := hy.origin
  have start := (ov_root_sibs (act := act) facts.ranges t.root).1
  have run := hwalk
  rw [ov_conc_fold, hz] at run
  rw [hz] at start
  have sibs := ov_sibs_fold (tc := c.tc) (val := val) facts.ranges t.steps start
  rw [run] at sibs
  by_cases frozen : walk.inFrozen = true
  · have fy := (capture_side (Sel.matchesCapture_prefix capture)).trans frozen
    exact (noAbove (x := x) (y := y) fun _ _ _ =>
      ⟨fun _ hz => (ov_place_frozen (hy.sibs facts.ranges) hz).trans fy,
       fun _ hb => (ov_base_frozen hb).trans fy⟩).1
  have frozen := Bool.eq_false_iff.mpr frozen
  -- An effect path has no content step.
  have plain : .content ∉ rest := by
    intro mem
    have mem : .content ∈ (f.path.place (Ty := Ty)).steps := by
      rw [← split]
      exact List.mem_append_right _ mem
    obtain ⟨step, _, made⟩ := List.mem_map.mp (show .content ∈ f.path.steps.map RowStep.toStepR from mem)
    cases step <;> cases made
  have outside : q.root.isFrozen = false :=
    (ov_fold_side facts.ranges sibs (fun mem => nd _ mem rfl) plain last).trans frozen
  have below : EnclosesIn now (some walk) (Sel.one q).places (Sel.one q).base? :=
    enclosed_prefix (tc := c.tc) (v := val) (st := now) rest _ nd (by rw [last]; exact encloses_self _)
  have each : ∀ a ∈ u.reach, NoProper (.one a) walk := by
    intro a ha
    cases walk with
    | one t' =>
      refine noProper_of_reached sibs (fun _ _ _ hb => by cases hb) below (by simp [Sel.places])
        (fun u hu => by rw [ov_mem_one.mp hu]; exact outside) ?_
      intro w hw z hz
      rw [ov_mem_one.mp hw]
      exact .inr (beside.1 a ha z (Sel.places_reach hz))
    | elems b es =>
      -- The entry names the length of the elements `t` selects.
      obtain ⟨len, inside⟩ : LengthEntry entry act (f.path.place (Ty := Ty)) es ∧ b.toPlace.covers q = true := by
        have whole : t.steps ++ rest = f.path.steps.map RowStep.toStepR := split
        have front : t.steps = (f.path.steps.take t.steps.length).map RowStep.toStepR := by
          rw [List.map_take, ← whole, List.take_left]
        have none_ : f.path.steps.take t.steps.length = [] := by
          rw [front, fold_rowSteps] at run
          refine Classical.byContradiction fun ne => ?_
          obtain ⟨_, one⟩ := rowReach_single _ _ _ ne run
          cases one
        rw [none_, List.map_nil] at front
        have start' : rootSel entry act (f.path.place (Ty := Ty)).root = some (.elems b es) := by
          rw [front] at run
          rw [show (f.path.place (Ty := Ty)).root = .refParam f.path.param from rfl, ← roots,
            show SRoot.refParam f.path.param = t.root from rootF, hz]
          exact run
        rw [front, List.nil_append] at whole
        refine ⟨?_, ?_⟩
        · cases path : f.path.steps with
          | nil => exact absurd (by rw [whole, path]; rfl) some'
          | cons s ss =>
            have shape : (f.path.place (Ty := Ty)).steps = RowStep.toStepR s :: ss.map RowStep.toStepR := by
              show f.path.steps.map RowStep.toStepR = _
              rw [path]
              rfl
            cases s with
            | measure m => exact ⟨b, es, m, _, start', shape, fun _ h => h⟩
            | field | payload =>
              exfalso
              rw [whole, path] at last
              change (ss.map RowStep.toStepR).foldl (ovStep c.tc val now) none = some (.one q) at last
              rw [ov_none] at last
              cases last
        · obtain ⟨t', ht', cov⟩ := below.outside.1 q (by simp [Sel.places]) outside
          refine ov_covers_trans ?_ cov
          rcases ov_cell_elems.mp ht' with ht' | ⟨_, n, rfl⟩
          · obtain ⟨k, rfl⟩ := sibs t' ht'
            exact ov_covers_below b.toPlace _
          · exact ov_covers_below b.toPlace _
      refine ⟨fun w hw z hz => ?_, fun w hw c' hc => ?_⟩
      · rw [show w = a from ov_mem_one.mp hw]
        exact ov_outside (clear_length clear entryU len a ha z hz)
      · rw [show w = a from ov_mem_one.mp hw, ← show b = c' from Option.some.inj hc]
        refine ov_outside_of fun nf => ?_
        cases e : a.covers b.toPlace with
        | false => rfl
        | true =>
          exact (ov_covers_trans e inside).symm.trans
            (ov_no_prefix_of_apart (ov_unfrozen nf (beside.1 a ha q (by simp [Sel.reach])))).2
  have proper := noProper_under each underU
  have captured := Sel.matchesCapture_prefix capture
  exact ⟨fun w hw z hz => proper.1 w hw z (captured.places_subset hz),
    fun w hw b hb => proper.2 w hw b (captured.base_eq ▸ hb)⟩

/-- Where the caller compared `w` with a place at or below `t`, what `w`
selects is above nothing `t` selects: a place above `t` is above that place,
which the comparison excludes [EFF-5]. -/
theorem reached_paths {w t : RPlace Ty} (facts : Facts c.tc c.proves val entry now act)
    (ground : ∀ a b, c.proves (.apart a b) = true → apartGround c.tc c.proves c.body val entry act a b = true)
    (roots : ∀ name, rootSel now act (.refParam name) = rootSel entry act (.refParam name))
    (h : reachedApart c (.path w) (.path t) = true) (hx : Selected c.tc val now act G (.path w) x)
    (hy : Selected c.tc val now act G (.path t) y) : NoProper x y := by
  simp only [reachedApart, Bool.and_eq_true, List.any_eq_true, List.isPrefixOf_iff_prefix] at h
  obtain ⟨param, g, _, ⟨rootT, pre⟩, answer⟩ := h
  have rootT : t.root = .refParam g.path.param := beq_iff_eq.mp rootT
  obtain ⟨a, hw⟩ : ∃ a, w.root = .refParam a := by
    cases hw : w.root with
    | refParam a => exact ⟨a, rfl⟩
    | _ => simp [hw] at param
  have rootG : (g.path.place (Ty := Ty)).root = .refParam g.path.param := rfl
  have checked := ground _ _ answer
  simp only [apartGround, hw, rootG, Bool.and_eq_true] at checked
  obtain ⟨_, rows⟩ := checked.2
  obtain ⟨e, _, eOk⟩ := List.any_eq_true.mp rows
  obtain ⟨coverW, others⟩ := Bool.and_eq_true_iff.mp eOk
  obtain ⟨f, _, fOk⟩ := List.any_eq_true.mp others
  obtain ⟨fCovers, apart⟩ := Bool.and_eq_true_iff.mp fOk
  obtain ⟨coverG, _⟩ := Bool.and_eq_true_iff.mp fCovers
  obtain ⟨u, v, hu, hv, apart, clear, _⟩ := compared_places apart
  have beside := query_apart apart hu hv
  have entryU := hu
  have hu := (rowPath_now (tc := c.tc) (val := val) e.path roots).trans hu
  have aboveW := covered_steps (covered_prefix coverW).1
  have cutX : Cut c.tc val now act e.path.place x := ⟨.path w, hx.resolved, hx.holds, aboveW.1, aboveW.2⟩
  have underU := cutX.facts.2.1.outside
  rw [hu] at underU
  exact covered_noProper facts roots hy (rootT.trans rootG.symm) pre coverG entryU hv beside clear underU

theorem reached_noProper (facts : Facts c.tc c.proves val entry now act)
    (ground : ∀ a b, c.proves (.apart a b) = true → apartGround c.tc c.proves c.body val entry act a b = true)
    (roots : ∀ name, rootSel now act (.refParam name) = rootSel entry act (.refParam name))
    (h : reachedApart c l r = true) (hx : Selected c.tc val now act G l x)
    (hy : Selected c.tc val now act G r y) : NoProper x y := by
  cases l with
  | cover => cases r <;> simp [reachedApart] at h
  | path w =>
    cases r with
    | cover => simp [reachedApart] at h
    | path t => exact reached_paths facts ground roots h hx hy

/-- `mayProperPrefixAt` over what two locations select. -/
theorem noProper_at (facts : Facts c.tc c.proves val entry now act)
    (ground : ∀ a b, c.proves (.apart a b) = true → apartGround c.tc c.proves c.body val entry act a b = true)
    (roots : ∀ name, rootSel now act (.refParam name) = rootSel entry act (.refParam name))
    (hx : Selected c.tc val now act G l x) (hy : Selected c.tc val now act G r y)
    (h : mayProperPrefixAt c l r = false) : NoProper x y := by
  cases reached : reachedApart c l r with
  | true => exact reached_noProper facts ground roots reached hx hy
  | false => exact (compare facts hx hy).1 (by simpa [mayProperPrefixAt, reached] using h)

end RowComparison

open RowComparison in
theorem rowComparisonSound : RowComparisonSound := by
  intro Ty _ c val entry now act cells _ hw roots answers ground comparisons
  have f : Facts c.tc c.proves val entry now act :=
    ⟨cells, hw, answers, fun _ _ _ _ ha hx hy =>
      compared comparisons ha (hx.comparedAt roots) (hy.comparedAt roots)⟩
  refine ⟨fun _ _ _ _ => compared comparisons, ?_⟩
  intro G l r x y hx hy
  have rest := RowComparison.compare f (selected hx) (selected hy)
  exact ⟨noProper_at f ground roots (selected hx) (selected hy), rest.2⟩

namespace RowComparison
open Joins

variable {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {now : Store}
  {act : ActId} {G : TargetMap} {a : AState Ty} {p : RPlace Ty} {x : Sel} {c : Ctx Ty}

/-- The elements a stored reference selects are slots of one base. -/
theorem stored_sibs (wf : rangesWellFormed now = true) {r : Root} {z : Sel}
    (h : (now.root? r).bind Held.sel? = some z) : SibsO (some z) := by
  obtain ⟨held, stored, sel⟩ := Option.bind_eq_some_iff.mp h
  cases held with
  | owned => cases sel
  | ref => cases sel; trivial
  | range => cases sel; exact (ov_root_range wf stored).1

/-- A bounded walk keeps the elements of a selection slots of its base. -/
theorem formation_sibs (wf : rangesWellFormed now = true) {ss : List (StepR Ty)} {o : Option Sel} (so : SibsO o)
    (he : ss.foldl (fun o s => o.bind fun z => formationStep tc val now z s) o = some x) : SibsO (some x) := by
  rw [← he]
  refine Joins.fold_inv SibsO so fun y hy k _ => ?_
  cases y with
  | none => trivial
  | some z =>
    show SibsO (formationStep tc val now z k)
    cases eq : formationStep tc val now z k with
    | none => trivial
    | some w =>
      have next := ov_sibs_step (tc := tc) (val := val) wf hy k
      rwa [(formation_ok eq).1] at next

/-- A bounded walk leaves no frozen value. -/
theorem formation_frozen (wf : rangesWellFormed now = true) {ss : List (StepR Ty)} (nd : .deref ∉ ss) {z : Sel}
    (sz : SibsO (some z)) (inside : z.inFrozen = true)
    (he : ss.foldl (fun o s => o.bind fun z => formationStep tc val now z s) (some z) = some x) :
    x.inFrozen = true := by
  have all : SibsO (ss.foldl (fun o s => o.bind fun z => formationStep tc val now z s) (some z)) ∧
      ∀ w, ss.foldl (fun o s => o.bind fun z => formationStep tc val now z s) (some z) = some w →
        w.inFrozen = true := by
    refine Joins.fold_inv (fun o : Option Sel => SibsO o ∧ ∀ w, o = some w → w.inFrozen = true)
      ⟨sz, fun w eq => by cases eq; exact inside⟩ fun y hy k mem => ?_
    cases y with
    | none => exact ⟨trivial, fun _ eq => by cases eq⟩
    | some v =>
      show SibsO (formationStep tc val now v k) ∧ ∀ w, formationStep tc val now v k = some w → w.inFrozen = true
      cases eq : formationStep tc val now v k with
      | none => exact ⟨trivial, fun _ eq => by cases eq⟩
      | some w =>
        have step := (formation_ok eq).1
        have next := ov_sibs_step (tc := tc) (val := val) wf hy.1 k
        rw [step] at next
        exact ⟨next, fun _ same => by
          cases same
          exact ov_step_frozen hy.1 (fun e => nd (e ▸ mem)) step (.inl (hy.2 v rfl))⟩
  exact all.2 x he

omit [DecidableEq Ty] in
/-- What a row's path selects from a captured argument lies in a frozen value
exactly where the argument does. -/
theorem row_side {path : RowPath} {v : Held} {q : Place} (held : v.sel? = some x) (sibs : SibsO (some x))
    (hq : q ∈ heldRowPlaces path (some v)) : q.root.isFrozen = x.inFrozen := by
  have hq : q ∈ ovPlaces (rowSels path.steps v.sel?) := by
    unfold heldRowPlaces at hq
    rw [Option.bind_some] at hq
    cases s : rowSels path.steps v.sel? with
    | none => rw [s] at hq; cases hq
    | some x => rw [s] at hq; exact hq
  obtain ⟨y, hy, cover⟩ := rowSels_below hq
  rw [held] at hy
  rw [ov_frozen_covers cover]
  exact ov_place_frozen sibs hy

omit [DecidableEq Ty] in
/-- A place outside every frozen value is beside each selection in one. -/
theorem beside_frozen {q : Place} {y : Sel} (nf : q.root.isFrozen = false) (sibs : SibsO (some y)) (inside : y.inFrozen = true) :
    (Sel.one q).beside y := by
  refine ⟨fun w hw z hz => ?_, fun w hw b hb => ?_, fun _ _ _ hb => by cases hb⟩
  · obtain rfl : w = q := List.mem_singleton.mp hw
    refine ov_clear_of fun _ other => ?_
    rw [ov_place_frozen sibs hz, inside] at other
    cases other
  · obtain rfl : w = q := List.mem_singleton.mp hw
    refine ov_outside_of fun _ => ?_
    refine Bool.eq_false_iff.mpr fun hit => ?_
    have same := ov_frozen_covers hit
    rw [nf] at same
    exact Bool.noConfusion (same.symm.trans ((ov_base_frozen hb).trans inside))

/-- What a valid reference variable holds. Outside the frozen values one of its
locations holds it. Read the location once. A different candidate at a join
may satisfy the anchor condition alone. -/
theorem holder {rt : Root → Option Ty} {b : Body Ty} (good : Joins.Good (fun _ => True) a)
    (shared : targetsShared tc val now rt b act G a = true)
    {h : Holder Ty} (hm : h ∈ a.holders) (hv : h.invalid = none) :
    ∃ y, (now.root? (.binding act h.name)).bind Held.sel? = some y ∧
      (y.inFrozen = false → ∃ l ∈ h.targets, Selected tc val now act G l y) := by
  have hit := List.all_eq_true.mp shared h hm
  rw [hv, Option.isSome_none, Bool.false_or] at hit
  cases he : now.root? (.binding act h.name) with
  | none => simp [he] at hit
  | some held =>
    cases ht : held.targets with
    | none => simp [he, ht] at hit
    | some ts =>
      simp only [he, ht, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at hit
      obtain ⟨y, hy, ht', he', side⟩ : ∃ y, held.sel? = some y ∧ y.places = ts ∧ y.base? = held.base ∧
          y.inFrozen = held.intoFrozen := by
        cases held with
        | owned => cases ht
        | ref z _ => cases ht; exact ⟨.one z, rfl, rfl, rfl, rfl⟩
        | range b es _ => exact ⟨.elems b es, rfl, Option.some.inj ht, rfl, rfl⟩
      refine ⟨y, hy, fun out => ?_⟩
      rcases hit with ⟨inside, _⟩ | ⟨_, l, hl, ⟨hh, _⟩, below⟩
      · rw [← side, out] at inside
        cases inside
      have hb := (Bool.and_eq_true_iff.mp below).1
      refine ⟨l, hl, (good.holders.paths h hm l hl).1, ?_, ?_⟩
      · rw [ht', he']
        exact hh
      cases l with
      | path => trivial
      | cover anchor id ss _ =>
        simp only [Loc.readsBelow] at hb
        cases hg : G id with
        | none => simp [hg] at hb
        | some z =>
          cases hs : stepsFrom tc val now z ss with
          | none => simp [hg, hs] at hb
          | some v =>
            simp only [hg, hs, Bool.and_eq_true] at hb
            exact ⟨z, hg, hb.1, v, hs, by simpa only [ht', he', ht, Option.any_some] using hb.2⟩

theorem direct (hd : .deref ∉ p.steps)
    (he : p.steps.foldl (fun o s => o.bind fun z => formationStep tc val now z s)
      (rootSel now act p.root) = some x) : Selected tc val now act G (.path p) x := by
  cases hr : rootSel now act p.root with
  | none => rw [hr, ov_formation_none] at he; contradiction
  | some z =>
    rw [hr] at he
    have start : Selected tc val now act G (.path ⟨p.root, []⟩) z := by
      refine ⟨by simp [Joins.Resolved, Loc.known], Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩, trivial⟩
      · cases z <;> simp [locSelects, Sel.matchesCapture, concretize, hr, Sel.places, Sel.base?]
      · simp [Loc.boundedAt, Loc.known, boundedIn, shapedAlong]
    exact start.extend hd he

theorem operand {rt : Root → Option Ty} (good : Joins.Good (fun _ => True) a)
    (shared : targetsShared c.tc val now rt c.body act G a = true) (wf : rangesWellFormed now = true)
    (hd : .deref ∉ (writtenSteps c p).2)
    (hv : (holderOf c p).all (fun r => (a.holders.find? (·.name == r)).any (·.invalid.isNone)) = true)
    (he : resolvePlaceWith (formationStep c.tc val now) c.body now act [] p = some x) :
    SibsO (some x) ∧ (x.inFrozen = false → ∃ l ∈ resolve a p, Selected c.tc val now act G l x) := by
  cases hh : holderOf c p with
  | none =>
    have nd : .deref ∉ p.steps := by simpa [writtenSteps, hh] using hd
    have one : resolve a p = [.path p] := by
      unfold resolve
      split
      · rename_i _ _ _ eq
        simp [eq] at nd
      · rfl
    have walk : p.steps.foldl (fun o s => o.bind fun z => formationStep c.tc val now z s)
        (rootSel now act p.root) = some x := by
      unfold resolvePlaceWith at he
      split at he
      · rename_i _ _ _ eq
        simp [eq] at nd
      · exact he
    exact ⟨formation_sibs wf (ov_root_sibs wf p.root).1 walk, fun _ => ⟨.path p, by simp [one], direct nd walk⟩⟩
  | some name =>
    rw [hh] at hv
    cases hg : a.holders.find? (·.name == name) with
    | none => simp [hg] at hv
    | some h =>
      have hn : h.name = name := by simpa using List.find?_some hg
      have valid : h.invalid = none := by simpa [hg] using hv
      obtain ⟨z, hz, located⟩ := holder good shared (List.mem_of_find?_eq_some hg) valid
      rw [hn] at hz
      unfold holderOf at hh
      split at hh
      · rename_i r rest hr es
        split at hh
        · rename_i ref
          have eq : r = name := Option.some.inj hh
          rw [← eq] at hg hz
          have nd : .deref ∉ rest := by simpa [writtenSteps, holderOf, hr, es, ref] using hd
          have walk : rest.foldl (fun o s => o.bind fun z => formationStep c.tc val now z s) (some z) = some x := by
            simp only [resolvePlaceWith, hr, es, ref, ↓reduceIte, List.lookup, hz] at he
            exact he
          have sibs := stored_sibs wf hz
          refine ⟨formation_sibs wf sibs walk, fun out => ?_⟩
          obtain ⟨l, hl, hs⟩ := located (Bool.eq_false_iff.mpr fun inside => by
            rw [formation_frozen wf nd sibs inside walk] at out
            cases out)
          refine ⟨l.extend rest, ?_, hs.extend nd walk⟩
          simp only [resolve, hr, es, hg]
          exact List.mem_map.mpr ⟨l, hl, rfl⟩
        · contradiction
      · contradiction

end RowComparison

open RowComparison in
theorem sharedTargetsApart : SharedTargetsApart := by
  intro C P Ty _ _ R m f fn j b a store trace rootTy holes releasing G p sel h held ts
    reached _ body state answers grounded frame shared _ _ hd hv he hm valid root targets static
  have good : Joins.Good (fun _ => True) a := by
    have hi := Realized.ins_of_stateAt body state
    have hj := (TargetIdentities.analysis_input hi).1
    obtain ⟨extra, pass⟩ := Joins.final_pass reached.1.1 reached.1.2.1 body
    rw [(pass.atNode hj).before] at hi
    exact Option.some.inj (Option.some.inj hi) ▸ (pass.goodAt hj).1
  have cells : LawfulCells R.tc := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, law⟩ := reached.1
    exact law
  have wf : heldWellFormed store f.act = true := by
    simp only [frameAgrees, Bool.and_eq_true] at frame
    exact frame.1.2.2
  have facts := Facts.sameStore cells wf answers
  have ranges := (Bool.and_eq_true_iff.mp wf).2
  obtain ⟨sx, written⟩ := operand (c := ctxAt R.tc (R.pr fn) b j) good shared ranges hd hv he
  obtain ⟨y, hy, located⟩ := holder good shared hm valid
  have safe : NoProper sel y := by
    by_cases frozen : sel.inFrozen = true ∨ y.inFrozen = true
    · exact (noAbove_frozen sx (stored_sibs ranges hy) frozen).1
    rw [not_or, Bool.not_eq_true, Bool.not_eq_true] at frozen
    obtain ⟨lw, hlw, hx⟩ := written frozen.1
    obtain ⟨l, hl, chosen⟩ := located frozen.2
    exact noProper_at (c := ctxAt R.tc (R.pr fn) b j) facts grounded (fun _ => rfl) hx chosen
      (static lw hlw l hl)
  rw [root, Option.bind_some] at hy
  have eq : y.places = ts ∧ y.base? = held.base := by
    cases held <;> cases targets <;> cases hy <;> exact ⟨rfl, rfl⟩
  rw [← eq.1, ← eq.2]
  exact fun w hw => ⟨safe.1 w hw, safe.2 w hw⟩

end Kernel
