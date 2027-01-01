module

public import Whitefoot.CallProof.MemberPairs
public import Whitefoot.CallProof.MemberWalk

/-! # A sibling write cannot replace an ancestor of a listed selection [PAR-1]

Even a selection with no elements has a base. A read of an element is
neither available nor needed to exclude replacement of that base.
-/

@[expose] public section


namespace Kernel.CallProof

variable {Q T : Type} [DecidableEq T] {c : Started SiteCode} {env : Env}
  {J : Judges Q} {r : LaunchReading SourcePt Q T} {ms : Nat → Machine SourcePt}
  {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
  {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
  {y z : StrandId} {k l : MemberKey} {d : Access}

omit [DecidableEq T] in
/-- If a proper descendant mapped above its ancestor it would overlap
the image of a different child, contradicting reflection of overlap. -/
theorem _root_.Kernel.LaunchReading.reflects_cover {P : Type} (view : LaunchReading P Q T)
    {pt : P} {act : ActId} {a b : Place}
    (covers : (view.place pt act a).covers (view.place pt act b) = true) :
    a.covers b = true := by
  have over := view.keeps pt act a b (Bool.or_eq_true_iff.mpr (.inl covers))
  rcases Bool.or_eq_true_iff.mp over with done | back
  · exact done
  obtain ⟨root, tail, eq⟩ := ov_covers_iff.mp back
  have same : b.below tail = a := by
    cases a
    cases b
    rw [Place.below, Place.mk.injEq]
    exact ⟨root.symm, eq⟩
  cases tail with
  | nil =>
    rw [← same]
    simpa [Place.below] using ov_covers_refl b
  | cons i is =>
    have mapped := ov_covers_trans covers (view.covers pt act _ _ (ov_covers_below b [i + 1]))
    have overlap := view.keeps pt act a _ (Bool.or_eq_true_iff.mpr (.inl mapped))
    rw [← same] at overlap
    exact absurd overlap (Bool.eq_false_iff.mp (ov_below_apart b [] is [] (Nat.ne_of_lt (Nat.lt_succ_self i))))

/-- A non-private entry and its actual selection. The selection may be
an empty range. The cut is over the base, the sole place, or a word
read on the way to the selection before crossing a handle. -/
def ListedBase (r : LaunchReading SourcePt Q T) (m : Machine SourcePt) (g : Frame SourcePt)
    (k : Nat) (w : Place) : Prop :=
  ∃ u ∈ ((r.views g.point).member k).accesses, u.own = false ∧
    ∃ q loc val sel, u.place = some q ∧ r.loc g.point q = some loc ∧ r.value m g k q val ∧
      r.Stands m g val loc.duringCall ∧
      loc.duringCall.select (r.cells g.point) val (r.store m g) g.act (r.targets m g) = some sel ∧
      (w.covers (r.place g.point g.act sel.storage) = true ∨
        ∃ word, (launchDenotes r m g).words k q word ∧ w.covers word = true)

/-- Any cut through one storage is above the resulting selection,
including the base of an empty range, when the result is ordinary. -/
theorem cut_storage {tc : TypeCells T} {val : Valuation} {S : Store} {start : Option Sel}
    {ss : List (StepR T)} {sel : Sel} {w : Place} {i : Nat} (nd : .deref ∉ ss)
    (cut : (ss.take i).foldl (ovStep tc val S) start = some (.one w))
    (selected : ss.foldl (ovStep tc val S) start = some sel) (nf : sel.inFrozen = false) :
    w.covers sel.storage = true := by
  rw [← List.take_append_drop i ss, List.foldl_append, cut] at selected
  have enc : Joins.Encloses (some (.one w)) sel.places sel.base? :=
    Joins.enclose_prefix (tc := tc) (v := val) (st := S) (ss.drop i) _
      (fun _ mem eq => nd (eq ▸ List.mem_of_mem_drop mem))
      (by rw [selected]; exact (RowComparison.encloses_self (st := S) sel).outside)
  have all := ViewsProof.storage_covers enc
  cases sel with
  | one a => exact all.1 a (List.mem_singleton.mpr rfl) nf
  | elems b es => exact all.2 b rfl nf

/-- The launch reading may rename the storage of a captured reference.
A corresponding selection suffices. No element need have been read. -/
theorem ListedBase.of_cut {m : Machine SourcePt} {i index : Nat} {w : Place}
    {tc : TypeCells T} {val : Valuation} {S : Store} {start : Option Sel}
    {ss : List (StepR T)} {sel : Sel} {u : FootAccess Q} {q : Q} {loc : Loc T} {v : Valuation}
    (mem : u ∈ ((r.views g.point).member index).accesses) (external : u.own = false)
    (place : u.place = some q) (named : r.loc g.point q = some loc) (value : r.value m g index q v)
    (stands : r.Stands m g v loc.duringCall)
    (selected : loc.duringCall.select (r.cells g.point) v (r.store m g) g.act (r.targets m g) = some sel)
    (nd : .deref ∉ ss) (cut : (ss.take i).foldl (ovStep tc val S) start = some (.one w))
    {actual : Sel} (walk : ss.foldl (ovStep tc val S) start = some actual)
    (same : r.place g.point g.act sel.storage = actual.storage) (nf : actual.inFrozen = false) :
    ListedBase r m g index w :=
  ⟨u, mem, external, q, loc, v, sel, place, named, value, stands, selected,
    .inl (same.symm ▸ cut_storage nd cut walk nf)⟩

theorem base_spared (W : WriterFacts J r (ms j) g members.length cells z l d)
    (grounds : LaunchGroundsAt J r (ms j) g) (spared : WritesSpareWordsAt r (ms j) g)
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (R : MemberLaunch c env ms p j st g members cells next z l)
    (ne : k.index ≠ l.index) {w : Place} (base : ListedBase r (ms j) g k.index w)
    (actual : ListedAt r.views (launchDenotes r) (ms p) (ms j) g z l d)
    (outside : ¬ OwnRoot z d.place.root) (writing : d.writes = true)
    (nf : d.place.root.isFrozen = false) :
    d.place.covers w = false := by
  obtain ⟨u, hu, un, q, loc, val, x, uq, named, value, stands, selected, under⟩ := base
  obtain ⟨_, v, hv, vn, vw, vc⟩ := (actual.ofWrite writing).resolve_left outside
  obtain ⟨sep, valid, pairs, backs⟩ := Ordinary.permittedPairs _ W.fits W.permits L.index R.index ne
  have pair := pairs u hu v hv
  have hw := vw writing
  have ordinary := W.ordinary (D := launchDenotes r (ms j) g) outside hv vc (fun _ _ _ _ _ _ h => h) u.use
  rcases vc with unknown | ⟨b, t, vb, ht, cd⟩
  · simp [pairOk, un, vn, hw, ordinary, uq, unknown] at pair
  simp [pairOk, un, vn, hw, ordinary, uq, vb] at pair
  have back := proved_of_pairOk un vn (by rw [hw, Bool.or_true]) ordinary uq vb (backs u hu v hv)
  rcases under with under | ⟨word, read, covered⟩
  case inr =>
    have clear := word_of_proved (grounds.positions spared) (o := k.origin) (n := k.site)
      valid ne read ht ⟨v, hv, vn, vb, hw⟩ pair back
    have apart := ov_unfrozen_right nf (ov_clear_covers clear (ov_covers_refl word) cd)
    exact Bool.eq_false_iff.mpr fun over => Bool.eq_false_iff.mp apart
      (Bool.or_eq_true_iff.mpr (.inr (ov_covers_trans over covered)))
  obtain ⟨listed, loc', val', name', value', stands', sel, selected', place, mem, rfl⟩ := ht
  have lists : (r.views g.point).Lists k.index q := ⟨u, hu, uq⟩
  have apart : x.Apart sel := by
    rcases valid with rfl | ⟨cl, proof, rels, form, steps, rfl⟩
    · exact grounds.selected_apart (ask := none) ⟨ne, lists, listed, pair, named, name'⟩
        value value' stands stands' selected selected'
    · rcases Nat.lt_or_gt_of_ne ne with lower | upper
      · exact grounds.selected_apart (ask := some rels)
          ⟨ne, lists, listed, ⟨lower, cl, proof, form, steps, pair⟩, named, name'⟩
          value value' stands stands' selected selected'
      · exact (grounds.selected_apart (ask := some rels)
          ⟨ne.symm, listed, lists, ⟨upper, cl, proof, form, steps, back⟩, name', named⟩
          value' value stands' stands selected' selected).swap
  apply Bool.eq_false_iff.mpr
  intro hit
  have covers := r.reflects_cover (ov_covers_trans cd (ov_covers_trans hit under))
  have ordinaryPlace : place.root.isFrozen = false :=
    (r.frozen g.point g.act place).symm.trans ((ov_frozen_covers cd).symm.trans nf)
  cases x with
  | one a =>
    exact Bool.eq_false_iff.mp (ov_unfrozen_right ordinaryPlace (apart.1 a (List.mem_singleton.mpr rfl) place mem))
      (Bool.or_eq_true_iff.mpr (.inr covers))
  | elems b es => exact Bool.eq_false_iff.mp (ov_unfrozen ordinaryPlace (apart.2.2 place mem b rfl)) covers

end Kernel.CallProof
