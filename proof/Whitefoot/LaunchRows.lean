module

public import Whitefoot.LaunchFrames
public import Whitefoot.OwnProofs.RowCuts

/-! # Two members below the field paths their caller compared [EFF-5, PAR-2] -/

@[expose] public section


namespace Kernel.LaunchFrame

open RowComparison Joins

variable {T K : Type} {m : Machine SourcePt} {f : Frame SourcePt}

def image (f : Frame SourcePt) : Sel → Sel
  | .one p => .one (p.renamed (rename f))
  | .elems b es => .elems ⟨b.toPlace.renamed (rename f), b.start⟩ (es.map (Place.renamed (rename f)))

private theorem reach (f : Frame SourcePt) (x : Sel) :
    (image f x).reach = x.reach.map (Place.renamed (rename f)) := by
  cases x with
  | one => rfl
  | elems b es => cases h : b.start <;> simp [image, Sel.reach, RunBase.keyed, h] <;> rfl

private theorem cover (f : Frame SourcePt) (a b : Place) :
    (a.renamed (rename f)).covers (b.renamed (rename f)) = a.covers b := by
  apply Bool.eq_iff_iff.mpr
  exact ⟨fun h => by simpa only [twice] using Place.renamed_covers (g := rename f) h, Place.renamed_covers⟩

private theorem frozen (f : Frame SourcePt) (p : Place) :
    (p.renamed (rename f)).root.isFrozen = p.root.isFrozen := by
  change (rename f p.root).isFrozen = _
  cases p.root with
  | binding a n =>
    simp only [rename, swapOwner]
    split
    · rfl
    · split <;> rfl
  | _ => rfl

private theorem apart {x y : Sel} (f : Frame SourcePt) (h : x.Apart y) : (image f x).Apart (image f y) := by
  have base {u v : Sel} (a : u.Apart v) :
      ∀ p ∈ (image f u).reach, ∀ b ∈ (image f v).base?, p.strikes b = false := by
    rw [reach]
    intro p hp b hb
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hp
    cases v with
    | one => cases hb
    | elems d es =>
      cases hb
      change (z.renamed (rename f)).strikes (d.toPlace.renamed (rename f)) = false
      simpa only [Place.strikes, cover, frozen] using a.2.1 z hz d rfl
  refine ⟨?_, base h, base h.swap⟩
  rw [reach, reach]
  intro p hp q hq
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
  rw [Place.clashes, frozen]
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨over, nf⟩ := Bool.and_eq_true_iff.mp bad
  exact Bool.eq_false_iff.mp (h.1 a ha b hb)
    (Bool.and_eq_true_iff.mpr ⟨Place.renamed_overlaps (inverse f) over, nf⟩)

private theorem clear {x y : Sel} (f : Frame SourcePt) (h : x.clears y) :
    (image f x).clears (image f y) := by
  have storage : (image f y).storage = y.storage.renamed (rename f) := by cases y <;> rfl
  have ne (a b : Place) : (a.renamed (rename f) != b.renamed (rename f)) = (a != b) := by
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne, ne_eq, (injective f).eq_iff]
  unfold Sel.clears
  rw [storage, frozen]
  intro nf
  specialize h nf
  cases x with
  | one p => simpa [Sel.clears, Sel.holds, Sel.places, image, cover] using h
  | elems b es =>
    change ((es.map (Place.renamed (rename f))).any (fun p => p.covers (y.storage.renamed (rename f))) ||
      (b.keyed && ((b.below [Layout.lengths]).renamed (rename f)).covers (y.storage.renamed (rename f)) &&
        y.storage.renamed (rename f) != (b.below [Layout.lengths]).renamed (rename f))) = false
    rw [cover, ne, List.any_map]
    simpa [Function.comp_def, cover, Sel.clears, Sel.holds, Sel.places] using h

variable {atRow : Store}

/-- The original parameter binding, possibly in a suspended outer activation. -/

def EntryAt (atRow : Store) (m : Machine SourcePt) (f : Frame SourcePt) (act : ActId) (x : String) : Prop :=
  m.store.root? (.binding (homeIn f.point.inside f.act (entryName x)) (entryName x)) =
    atRow.root? (.binding act (entryName x))

private theorem lookup (s : Store) (f : Frame SourcePt) (r : Root) :
    (s.renamed (rename f)).root? (rename f r) = (s.root? r).map (Held.renamed (rename f)) := by
  have eq (x : Root) : (rename f x == rename f r) = (x == r) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, beq_iff_eq]
    exact (Function.LeftInverse.injective (inverse f)).eq_iff
  simp [Store.root?, Store.renamed, List.find?_map, Function.comp_def, eq]

variable {src₀ : Source} {L : Ledger}

private theorem root {act : ActId} {x : String} (e : EntryAt atRow m f act x) :
    rootSel (siteStore src₀ L m f) f.act (.refParam x) = (rootSel atRow act (.refParam x)).map (image f) := by
  have l := lookup m.store f (rename f (.binding f.act (entryName x)))
  rw [inverse] at l
  have g : rename f (.binding f.act (entryName x)) =
      .binding (homeIn f.point.inside f.act (entryName x)) (entryName x) := by simp [rename, swapOwner]
  rw [g, show _ = _ from e] at l
  simp only [rootSel]
  rw [siteStore_ordinary src₀ L m f (.binding f.act (entryName x)) (by simp [openingKey, ov_isEntryName])]
  rw [show launchStore m f = m.store.renamed (rename f) from rfl, l]
  cases atRow.root? (.binding act (entryName x)) with
  | none => rfl
  | some a => cases a <;> rfl

def fields (T : Type) (x : String) (ns : List Nat) : RPlace T :=
  ⟨.refParam x, ns.map StepR.field⟩

variable [DecidableEq T] {tc : TypeCells T} {val : Valuation} {act : ActId} {x : String} {ns : List Nat}

private theorem noDeref (T : Type) [DecidableEq T] (x : String) (ns : List Nat) :
    (fields T x ns).hasDeref = false := by
  apply Bool.eq_false_iff.mpr
  simp [RPlace.hasDeref, fields]

private theorem held (s : Store) : (fields T x ns).heldAt tc val s act = true := by
  rw [RPlace.heldAt, noDeref, Bool.not_false, Bool.true_and]
  simp only [boundsHold, boundedIn, shapedAlong,
    Bool.and_eq_true, List.all_eq_true, fields, List.getElem?_map]
  constructor <;> intro i _ <;> cases ns[i]? <;> simp [Sel.stepShaped]

omit [DecidableEq T] in
private theorem fieldSelection (e : EntryAt atRow m f act x) (v : Valuation) (ns : List Nat) :
    concretize siteCells v (siteStore src₀ L m f) f.act (fields String x ns) =
      (concretize tc val atRow act (fields T x ns)).map (image f) := by
  unfold concretize fields
  simp only [root e]
  generalize rootSel atRow act (.refParam x) = o
  induction ns generalizing o with
  | nil => rfl
  | cons n ns ih =>
    simp only [List.map_cons, List.foldl_cons]
    have step : ((o.map (image f)).bind fun a => selStep siteCells v (siteStore src₀ L m f) a (.field n)) =
        (o.bind fun a => selStep tc val atRow a (.field n)).map (image f) := by
      cases o with
      | none => rfl
      | some a => cases a <;> rfl
    rw [step]
    exact ih _

/-- A successful walk below the named fields determines their selection,
including when the final selection is an empty range. -/
private theorem below {p : RPlace String} {v : Valuation} {z : Sel}
    (e : EntryAt atRow m f act x) (hr : p.root = .refParam x)
    (pre : ns.map (StepR.field (Ty := String)) <+: p.steps)
    (hd : StepR.deref ∉ p.steps)
    (hz : concretize siteCells v (siteStore src₀ L m f) f.act p = some z) :
    ∃ u, (fields T x ns).Stands tc val atRow act u ∧ Encloses (some (image f u)) z.places z.base? := by
  obtain ⟨tail, steps⟩ := pre
  have cut : p.steps = (fields String x ns).steps ++ tail := steps.symm
  unfold concretize at hz
  rw [hr, cut, List.foldl_append] at hz
  change tail.foldl (ovStep siteCells v (siteStore src₀ L m f))
    (concretize siteCells v (siteStore src₀ L m f) f.act (fields String x ns)) = some z at hz
  rw [fieldSelection (tc := tc) (val := val) e] at hz
  have enc := enclosed_prefix (tc := siteCells) (v := v) (st := siteStore src₀ L m f) tail
    ((concretize tc val atRow act (fields T x ns)).map (image f))
    (fun a ha eq => hd (by rw [cut]; exact List.mem_append.mpr (.inr (eq ▸ ha))))
    (ts := z.places) (base := z.base?) (by rw [hz]; exact encloses_self z)
  obtain ⟨_, someSel⟩ := present enc
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp someSel
  rw [someSel] at enc
  exact ⟨u, ⟨held _, hu⟩, enc.outside⟩

/-- The current entry corresponding to one source cover. The correspondence
says nothing about a second path or about separation. -/
structure Named (atRow : Store) (m : Machine SourcePt) (f : Frame SourcePt) (act : ActId) (b : Boundary T K)
    (o : OverlapAt T) (x : String) (p : RPlace String) (write : Bool) (ns : List Nat) : Prop where
  entry : EntryAt atRow m f act x
  pre : ns.map (StepR.field (Ty := String)) <+: p.steps
  row : ∃ w path, (w, path) ∈ b.rowCovers ∧ (w || !write) = true ∧ o.resolve path = some (.path (fields T x ns))

def Names (src : Source) (atRow : Store) (m : Machine SourcePt) (f : Frame SourcePt) (act : ActId)
    (b : Boundary T K) (o : OverlapAt T) (p : SitePlace) : Prop :=
  ∀ d, src.fnDecl? p.fn = some d → ∀ e ∈ rowEntries d, p.place.root = .refParam e.param →
    ∀ ss, e.fieldPath? src = some ss → ∃ ns path,
      ss = ns.map StepR.field ∧ EntryAt atRow m f act e.param ∧
      (e.writes, path) ∈ b.rowCovers ∧ o.resolve path = some (.path (fields T e.param ns))

omit [DecidableEq T] in
private theorem named {src : Source} {p : SitePlace} {d : Tree} {e : EffectEntry} {write : Bool}
    {b : Boundary T K} {o : OverlapAt T} (names : Names src atRow m f act b o p)
    (decl : src.fnDecl? p.fn = some d) (mem : e ∈ rowEntries d) (hr : p.place.root = .refParam x)
    (ok : (e.writes || !write) && e.covers src x p.place.steps) :
    ∃ ns, Named atRow m f act b o x p.place write ns := by
  obtain ⟨hw, covers⟩ := Bool.and_eq_true_iff.mp ok
  unfold EffectEntry.covers at covers
  obtain ⟨eq, pre⟩ := Bool.and_eq_true_iff.mp covers
  cases beq_iff_eq.mp eq
  cases h : e.fieldPath? src with
  | none => rw [h] at pre; contradiction
  | some ss =>
    obtain ⟨ns, path, rfl, entry, row, res⟩ := names d decl e mem hr ss h
    rw [h] at pre
    exact ⟨ns, entry, List.isPrefixOf_iff_prefix.mp pre, e.writes, path, row, hw, res⟩

variable [TypeSys T] [ContractReads K] {b : Boundary T K} {o : OverlapAt T}

private theorem underRow {p : RPlace String} {write : Bool} (h : Named atRow m f act b o x p write ns) :
    (comparedCovers b).any (fun t => (!write || t.1) && o.covers t.2 (fields T x ns)) = true := by
  obtain ⟨w, path, mem, hw, res⟩ := h.row
  refine List.any_eq_true.mpr ⟨(w, path), List.mem_append.mpr (.inl mem), ?_⟩
  have self (p : RPlace T) : p.take p.steps.length = p := by simp [RPlace.take]
  simp [OverlapAt.covers, res, self, judge_self, Bool.or_comm, hw]

/-- A selected descendant also spares the storage at every successful
prefix on the other side. -/
def Spares (src₀ : Source) (L : Ledger) (m : Machine SourcePt) (f : Frame SourcePt) (v : Valuation) (p : RPlace String) (y : Sel) : Prop :=
  ∀ k z, concretize siteCells v (siteStore src₀ L m f) f.act (p.take k) = some z → y.clears z

omit [TypeSys T] in
private theorem spares {p : RPlace String} {v : Valuation} {u y : Sel}
    (entry : EntryAt atRow m f act x) (hr : p.root = .refParam x)
    (pre : ns.map (StepR.field (Ty := String)) <+: p.steps) (hd : StepR.deref ∉ p.steps)
    (full : (fields T x ns).Stands tc val atRow act u) (sep : y.Apart (image f u))
    (short : ∀ k z, ((fields T x ns).take k).Stands tc val atRow act z → y.clears (image f z)) :
    Spares src₀ L m f v p y := by
  intro k z hz
  obtain ⟨tail, eq⟩ := pre
  by_cases early : k ≤ ns.length
  · have small (A : Type) : (fields A x ns).take k = fields A x (ns.take k) := by
      simp [fields, RPlace.take]
    have cut : p.take k = fields String x (ns.take k) := by
      simp [RPlace.take, hr, ← eq, List.take_append_of_le_length (by simpa using early :
        k ≤ (ns.map (StepR.field (Ty := String))).length), fields]
    rw [cut, fieldSelection (tc := tc) (val := val) entry] at hz
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hz
    exact short k a (by rw [small]; exact ⟨held _, ha⟩)
  · have longer : ns.map (StepR.field (Ty := String)) <+: (p.take k).steps := by
      simp only [RPlace.take, ← eq, List.take_append, List.length_map, List.take_of_length_le
        (show (ns.map (StepR.field (Ty := String))).length ≤ k by simp; omega)]
      exact List.prefix_append _ _
    obtain ⟨a, ha, enc⟩ := below (tc := tc) (val := val) entry (p := p.take k) hr longer
      (fun mem => hd (List.mem_of_mem_take mem)) hz
    cases Option.some.inj (ha.2.symm.trans full.2)
    exact clears_of_apart (apart_under sep (encloses_self (st := atRow) _).outside enc)

theorem descendants {p q : RPlace String} {v w : Valuation} {y : String} {ms : List Nat}
    {u z : Sel} (rows : RowApartOn (fun _ => True) b o val atRow act)
    (hp : p.root = .refParam x) (hq : q.root = .refParam y) (diff : x ≠ y)
    (a : Named atRow m f act b o x p true ns) (d : Named atRow m f act b o y q false ms)
    (plain : StepR.deref ∉ p.steps) (plain' : StepR.deref ∉ q.steps)
    (left : concretize siteCells v (siteStore src₀ L m f) f.act p = some u)
    (right : concretize siteCells w (siteStore src₀ L m f) f.act q = some z) :
    u.Apart z ∧ Spares src₀ L m f v p z ∧ Spares src₀ L m f w q u := by
  obtain ⟨l, hl, enc⟩ := below (tc := o.tc) (val := val) a.entry hp a.pre plain left
  obtain ⟨r, hr, enc'⟩ := below (tc := o.tc) (val := val) d.entry hq d.pre plain' right
  have yes : rowApart b o (fields T x ns) (fields T y ms) = true := by
    unfold rowApart coversApart
    simp only [noDeref, Bool.not_false, Bool.true_and]
    change ((x != y) && _) = true
    exact Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr diff,
      Bool.or_eq_true_iff.mpr (.inl (Bool.and_eq_true_iff.mpr ⟨underRow a, underRow d⟩))⟩
  have first := rows _ _ _ _ _ (fun _ _ _ _ => ⟨trivial, trivial⟩) (.inl yes) (.inl rfl) (.inl rfl) hr
  have second := rows _ _ _ _ _ (fun _ _ _ _ => ⟨trivial, trivial⟩) (.inr yes) (.inl rfl) (.inl rfl) hl
  have sep := apart f (first.1 l hl)
  exact ⟨apart_under sep enc enc',
    spares a.entry hp a.pre plain hl (apart_under sep.swap enc' (encloses_self (st := atRow) _).outside)
      (fun k t ht => clears_under (clear f (first.2 k t ht)) enc'),
    spares d.entry hq d.pre plain' hr (apart_under sep enc (encloses_self (st := atRow) _).outside)
      (fun k t ht => clears_under (clear f (second.2 k t ht)) enc)⟩


theorem selections {src : Source} {p q : SitePlace} {v w : Valuation} {u z : Sel}
    (rows : RowApartOn (fun _ => True) b o val atRow act)
    (names : Names src atRow m f act b o p) (names' : Names src atRow m f act b o q)
    (says : rowCoversApart src p q = true)
    (left : concretize siteCells v (siteStore src₀ L m f) f.act p.place = some u)
    (right : concretize siteCells w (siteStore src₀ L m f) f.act q.place = some z) :
    u.Apart z ∧ Spares src₀ L m f v p.place z ∧ Spares src₀ L m f w q.place u := by
  have plain (r : SitePlace) (kept : r.place.steps.all comparableStep = true) : StepR.deref ∉ r.place.steps :=
    fun h => Bool.false_ne_true (List.all_eq_true.mp kept _ h)
  obtain ⟨hp, hq⟩ := rowCoversApart_paths says
  have lp := plain p hp.2
  have lq := plain q hq.2
  unfold rowCoversApart at says
  have given := (Bool.and_eq_true_iff.mp says).2
  split at given
  · rename_i x y d rootP rootQ decl
    obtain ⟨roots, ways⟩ := Bool.and_eq_true_iff.mp given
    obtain ⟨fn, diff⟩ := Bool.and_eq_true_iff.mp roots
    have decl' : src.fnDecl? q.fn = some d := by rw [← beq_iff_eq.mp fn, decl]
    rcases Bool.or_eq_true_iff.mp ways with lr | rl
    · obtain ⟨a, b'⟩ := Bool.and_eq_true_iff.mp lr
      obtain ⟨e, he, ok⟩ := List.any_eq_true.mp a
      obtain ⟨e', he', ok'⟩ := List.any_eq_true.mp b'
      obtain ⟨_, a⟩ := named (write := true) names decl he rootP ok
      obtain ⟨_, d'⟩ := named (write := false) names' decl' he' rootQ ok'
      exact descendants rows rootP rootQ (bne_iff_ne.mp diff) a d' lp lq left right
    · obtain ⟨a, b'⟩ := Bool.and_eq_true_iff.mp rl
      obtain ⟨e, he, ok⟩ := List.any_eq_true.mp a
      obtain ⟨e', he', ok'⟩ := List.any_eq_true.mp b'
      obtain ⟨_, a⟩ := named (write := false) names decl he rootP ok
      obtain ⟨_, d'⟩ := named (write := true) names' decl' he' rootQ ok'
      obtain ⟨sep, s, t⟩ := descendants rows rootQ rootP (Ne.symm (bne_iff_ne.mp diff)) d' a lq lp right left
      exact ⟨sep.swap, t, s⟩
  · contradiction

theorem joined {src : Source} {p q : SitePlace} {v w : Valuation} {same : List (Option Nat)}
    (rows : RowApartOn (fun _ => True) b o val atRow act)
    (names : Names src atRow m f act b o p) (names' : Names src atRow m f act b o q)
    (says : rowCoversApart src p q = true)
    (agree : ∀ i j, same[j]? = some (some i) → v (.at i) = w (.at j)) :
    let ps := comparedPaths (p.loc.mapSyms (siteSide same false)) (q.loc.mapSyms (siteSide same true))
    LaunchApart siteCells (joinSides v w) (siteStore src₀ L m f) f.act ps := by
  obtain ⟨hp, hq⟩ := rowCoversApart_paths says
  simp only [SitePlace.loc, hp.1, hq.1, Loc.mapSyms, comparedPaths, LaunchApart]
  have l : joinSides v w ∘ siteSide same false = v := funext (joinSides_first same v w)
  have r : joinSides v w ∘ siteSide same true = w := funext (joinSides_second agree)
  constructor
  · cases hl : concretize siteCells v (siteStore src₀ L m f) f.act p.place with
    | none => simp [Query.holds, concretize_mapSyms, l, hl]
    | some u =>
      cases hr : concretize siteCells w (siteStore src₀ L m f) f.act q.place with
      | none => simp [Query.holds, concretize_mapSyms, r, hr]
      | some z =>
        exact query_of_apart (by rw [concretize_mapSyms, l, hl]) (by rw [concretize_mapSyms, r, hr])
          (selections rows names names' says hl hr).1
  · intro x y left right
    rw [concretize_mapSyms, l] at left
    rw [concretize_mapSyms, r] at right
    obtain ⟨_, first, second⟩ := selections rows names names' says left right
    constructor
    · intro k z hit
      rw [RPlace.take_mapSyms, concretize_mapSyms, l] at hit
      exact first k z hit
    · intro k z hit
      rw [RPlace.take_mapSyms, concretize_mapSyms, r] at hit
      exact second k z hit

end Kernel.LaunchFrame
