module

public import Whitefoot.ViewsProof.Overlap
public import Whitefoot.ViewsProof.Positions

/-!
# Where the words a location's positions read lie

A walk reads a descriptor before it may cross a handle. The cut at the
owner of the word survives that crossing. Only ordinary storage reached
by the walk must lie under that owner.
-/

@[expose] public section


namespace Kernel
namespace ViewsProof

open Joins RowComparison

variable {T : Type} {tc : TypeCells T} {val : Valuation} {st : Store} {act : ActId}
  {targets : Nat × String → Option Sel}

/-- The descriptor owner is selected at a cut of the original walk. -/
structure WordOf (cut : Place → Prop) (x : Sel) (w : Place) : Prop where
  storage : ∃ (q : Place) (d : Nat), w = q.below [d] ∧ cut q
  beside : ∀ z ∈ x.reach, z.clashes w = false

def OwnerCut [DecidableEq T] (tc : TypeCells T) (val : Valuation) (st : Store) (act : ActId)
    (targets : Nat × String → Option Sel) (l : Loc T) (q : Place) : Prop :=
  ∃ c : Loc T, c.CutOf l ∧ c.select tc val st act targets = some (.one q)

theorem reach_under {o : Option Sel} {x : Sel} (h : Encloses o x.places x.base?) :
    ∀ z ∈ x.reach, z.root.isFrozen = false → (∃ p, ovCell o p ∧ p.covers z = true) ∨
      ∃ (b : RunBase) (es : List Place), o = some (.elems b es) ∧ b.keyed = true ∧
        z = b.below [Layout.lengths] := by
  intro z hz nf
  cases x with
  | one p => exact .inl (h.1 z hz nf)
  | elems b es =>
    rcases ov_reach_elems.mp (show z ∈ ovReach (some (.elems b es)) from hz) with mem | ⟨map, rfl⟩
    · exact .inl (h.1 z mem nf)
    · rcases h.2 b rfl nf with ⟨p, hp, cov⟩ | ⟨base, es', eq, hp, hk⟩
      · exact .inl ⟨p, hp, ov_covers_trans cov (ov_covers_below _ _)⟩
      · exact .inr ⟨base, es', eq, hk.trans map, by rw [hp]⟩

/-- A storage at which a walk stands is over all the walk then selects. -/
theorem storage_covers {q : Place} {x : Sel} (h : Encloses (some (.one q)) x.places x.base?) :
    (∀ z ∈ x.reach, z.root.isFrozen = false → q.covers z = true) ∧
      ∀ b ∈ x.base?, b.root.isFrozen = false → q.covers b = true := by
  constructor
  · intro z hz nf
    rcases reach_under h z hz nf with ⟨p, hp, cov⟩ | ⟨_, _, e, _⟩
    · rwa [ov_cell_one.mp hp] at cov
    · cases e
  · intro b hb nf
    rcases h.2 b hb nf with ⟨p, hp, cov⟩ | ⟨_, _, e, _, _⟩
    · rwa [ov_cell_one.mp hp] at cov
    · cases e

theorem slot_beside {q z : Place} {i d : Nat} {rest : Path} (ne : i ≠ d)
    (h : (q.below (i :: rest)).covers z = true) : z.overlaps (q.below [d]) = false := by
  have apart : (q.below (i :: rest)).overlaps (q.below [d]) = false := by
    refine ov_overlaps_false fun _ => ⟨fun h => ?_, fun h => ?_⟩
    · have h := (List.prefix_append_right_inj q.path).mp h
      exact ne (List.cons_prefix_cons.mp h).1
    · have h := (List.prefix_append_right_inj q.path).mp h
      exact ne (List.cons_prefix_cons.mp h).1.symm
  exact ov_apart_of_covers apart h (ov_covers_refl _)

theorem word_index {s : StepR T} {d : Nat} {last : Bool} (hd : d ∈ s.positionWords tc last) :
    d ≠ Layout.slots ∧ d ≠ Layout.len := by
  have named : d = Layout.head ∨ d = Layout.cap ∨ d = Layout.bounds := by
    cases s <;> simp only [StepR.positionWords] at hd <;> (try split at hd) <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd <;>
      first
        | exact hd.elim .inl fun e => .inr (.inl e)
        | exact .inr (.inl hd)
        | exact .inr (.inr hd)
  rcases named with rfl | rfl | rfl <;> decide

/-- The step that reads word `d` of a storage selects places beside it: slots,
or the word `len`. -/
theorem step_beside {q : Place} {s : StepR T} {d : Nat} {last : Bool} (hd : d ∈ s.positionWords tc last)
    {x : Sel} (h : Encloses (selStep tc val st (.one q) s) x.places x.base?) :
    ∀ z ∈ x.reach, z.root.isFrozen = false → z.overlaps (q.below [d]) = false := by
  have word := word_index hd
  -- A run of slots is no selection of a map's entries.
  have run : ∀ (start : Nat) {sub : Subscript} {hh cc : Nat} {offs : List Nat},
      Encloses (some (.elems (q.run.advance start) (slotPlaces sub q hh cc offs))) x.places x.base? →
      ∀ z ∈ x.reach, z.root.isFrozen = false → z.overlaps (q.below [d]) = false := by
    intro start sub hh cc offs h z hz nf
    rcases reach_under h z hz nf with ⟨p, hp, cov⟩ | ⟨b, _, e, map, _⟩
    · rcases ov_cell_elems.mp hp with mem | ⟨map, _⟩
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp mem
        exact slot_beside (rest := [_]) word.1.symm cov
      · cases map
    · cases e
      cases map
  have nothing : Encloses none x.places x.base? → ∀ z ∈ x.reach, z.root.isFrozen = false → z.overlaps (q.below [d]) = false := by
    intro h z hz nf
    rcases reach_under h z hz nf with ⟨_, hp, _⟩ | ⟨_, _, e, _⟩
    · exact (ov_cell_none hp).elim
    · cases e
  cases s with
  | index t i =>
    simp only [selStep] at h
    cases e : descriptor st q with
    | none => rw [e] at h; exact nothing h
    | some v =>
      obtain ⟨n, hh, c⟩ := v
      rw [e] at h
      intro z hz nf
      have h : Encloses (some (.one (q.below (Layout.slotPath ((tc.subscript t).slot hh c (val i))))))
          x.places x.base? := h
      exact slot_beside (rest := [_]) word.1.symm ((storage_covers h).1 z hz nf)
  | range t lo hi =>
    simp only [selStep] at h
    cases e : descriptor st q with
    | none => rw [e] at h; exact nothing h
    | some v => rw [e] at h; exact run (val lo) h
  | page t k =>
    simp only [selStep] at h
    cases e : descriptor st q with
    | none => rw [e] at h; exact nothing h
    | some v => rw [e] at h; exact run (val k * tc.pageSize t) h
  | segAll t =>
    simp only [selStep] at h
    cases e : descriptor st q with
    | none => rw [e] at h; exact nothing h
    | some v => rw [e] at h; exact run 0 h
  | part t w =>
    simp only [selStep] at h
    cases e : descriptor st q with
    | none => rw [e] at h; exact nothing h
    | some v => rw [e] at h; exact run 0 h
  | segment t i =>
    simp only [selStep] at h
    split at h
    · rename_i v _ hh c _ _
      cases e : tc.segmentExtent t v (val i) with
      | none => rw [e] at h; exact nothing h
      | some ab => rw [e] at h; exact run ab.1 h
    · exact nothing h
  | measure m =>
    have hm : m = Layout.len := by
      simp only [StepR.positionWords] at hd
      split at hd
      · rename_i both
        exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp both).2
      · cases hd
    subst hm
    intro z hz nf
    exact slot_beside (rest := []) word.2.symm ((storage_covers h).1 z hz nf)
  | content => cases hd
  | deref => cases hd
  | field _ => cases hd
  | payload _ _ => cases hd
  | key _ => cases hd
  | keys _ => cases hd

/-- After reading a descriptor, a walk either selects a proper child at
some cut or ends with a range based at the descriptor. Slicing the
range again, even down to zero elements, retains that base. -/
theorem after_position [DecidableEq T] {ss : List (StepR T)} {o : Option Sel} {k d : Nat}
    {s : StepR T} {last : Bool} {q : Place} {u : Sel} {seen : Place → Prop}
    (at_ : ss[k]? = some s) (hd : d ∈ s.positionWords tc last)
    (start : (ss.take k).foldl (ovStep tc val st) o = some (.one q))
    (finish : ss.foldl (ovStep tc val st) o = some u)
    (record : ∀ pre, pre <+: ss → ∀ p, pre.foldl (ovStep tc val st) o = some (.one p) → seen p) :
    (∃ i tail, seen (q.below (i :: tail))) ∨ ∃ b ∈ u.base?, b.toPlace = q := by
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp at_
  have split : ss.take k ++ (s :: ss.drop (k + 1)) = ss := by
    rw [← eq, ← List.drop_eq_getElem_cons lt, List.take_append_drop]
  have walk : (ss.drop (k + 1)).foldl (ovStep tc val st) (selStep tc val st (.one q) s) = some u := by
    rw [← split, List.foldl_append, start] at finish
    exact finish
  have cuts : ∀ pre, pre <+: ss.drop (k + 1) → ∀ p,
      pre.foldl (ovStep tc val st) (selStep tc val st (.one q) s) = some (.one p) → seen p := by
    rintro pre ⟨rest, e⟩ p hit
    refine record (ss.take k ++ (s :: pre)) ⟨rest, ?_⟩ p ?_
    · rw [List.append_assoc, List.cons_append, e, split]
    · rw [List.foldl_append, start]
      exact hit
  suffices go : ∀ (ts : List (StepR T)) (a : Option Sel),
      ts.foldl (ovStep tc val st) a = some u →
      (∀ pre, pre <+: ts → ∀ p, pre.foldl (ovStep tc val st) a = some (.one p) → seen p) →
      (a = none ∨ (∃ i tail, a = some (.one (q.below (i :: tail)))) ∨
        ∃ key es, a = some (.elems ⟨q, key⟩ es) ∧ SlotsOf q es) →
      (∃ i tail, seen (q.below (i :: tail))) ∨ ∃ b ∈ u.base?, b.toPlace = q by
    exact go _ _ walk cuts (ov_one_shape q s (by rintro rfl; cases hd) (by rintro rfl; cases hd))
  intro ts
  induction ts with
  | nil =>
    rintro a end_ keep (rfl | ⟨i, tail, rfl⟩ | ⟨key, es, rfl, _⟩)
    · cases end_
    · exact .inl ⟨i, tail, keep [] ⟨[], rfl⟩ _ rfl⟩
    · cases end_
      exact .inr ⟨_, rfl, rfl⟩
  | cons t ts ih =>
    rintro a end_ keep (rfl | ⟨i, tail, rfl⟩ | ⟨key, es, rfl, slots⟩)
    · change ts.foldl (ovStep tc val st) none = some u at end_
      rw [ov_none] at end_
      cases end_
    · exact .inl ⟨i, tail, keep [] ⟨_, rfl⟩ _ rfl⟩
    · refine ih (selStep tc val st (.elems ⟨q, key⟩ es) t) end_ ?_ ?_
      · rintro pre ⟨rest, e⟩ p hit
        exact keep (t :: pre) ⟨rest, by rw [List.cons_append, e]⟩ p hit
      · by_cases ref : t = .deref
        · subst t
          exact .inr (.inr ⟨key, es, rfl, slots⟩)
        rcases ov_elems_shape (tc := tc) (val := val) (st := st) ⟨q, key⟩ es t ref with
          e | ⟨p, mem, e⟩ | ⟨es', sub, e⟩ | ⟨_, _, e⟩
        · exact .inl e
        · obtain ⟨i, rfl⟩ := slots p mem
          exact .inr (.inl ⟨Layout.slots, [i], e⟩)
        · exact .inr (.inr ⟨key, es', e, fun p hp => slots p (sub.subset hp)⟩)
        · exact .inr (.inl ⟨Layout.lengths, [es.length], e⟩)

/-- A word read along a walk of steps, each cut of which stands over what the
walk selects. -/
theorem word_of_walk {ss : List (StepR T)} {o : Option Sel} {x sel : Sel} {k d : Nat} {s : StepR T} {last : Bool}
    {cut : Place → Prop} (owner : ∀ q, (ss.take k).foldl (ovStep tc val st) o = some (.one q) → cut q)
    (cuts : ∀ n, Encloses ((ss.take n).foldl (ovStep tc val st) o) x.places x.base?)
    (at_ : ss[k]? = some s) (hd : d ∈ s.positionWords tc last)
    (selects : (ss.take k ++ [StepR.measure d]).foldl (ovStep tc val st) o = some sel) {w : Place}
    (hw : w ∈ sel.reach) : WordOf cut x w := by
  have notLen := (word_index hd).2
  rw [List.foldl_append] at selects
  have after := cuts (k + 1)
  rw [List.take_add_one, at_, List.foldl_append] at after
  cases e : (ss.take k).foldl (ovStep tc val st) o with
  | none => rw [e] at selects; cases selects
  | some base =>
    rw [e] at selects after
    have selects : selStep tc val st base (.measure d) = some sel := selects
    cases base with
    | elems b es =>
      have no : (d == Layout.len && b.keyed) = false := by rw [beq_false_of_ne notLen, Bool.false_and]
      simp [selStep, no] at selects
    | one q =>
      cases selects
      cases List.mem_singleton.mp hw
      have after : Encloses (selStep tc val st (.one q) s) x.places x.base? := after
      exact ⟨⟨q, d, rfl, owner q e⟩, fun z hz => ov_outside_of (step_beside hd after z hz)⟩

variable [DecidableEq T]

/-- A descriptor owner together with the next child or the range at
the end of the walk. A cover has two walks, one ending at its anchor. -/
def PositionOwner (tc : TypeCells T) (val : Valuation) (st : Store) (act : ActId)
    (targets : Nat × String → Option Sel) (l : Loc T) (x : Sel) (q : Place) : Prop :=
  OwnerCut tc val st act targets l q ∧
    ((∃ i tail, OwnerCut tc val st act targets l (q.below (i :: tail))) ∨
      (∃ b ∈ x.base?, b.toPlace = q) ∨
      ∃ u, concretize tc val st act l.known = some u ∧ ∃ b ∈ u.base?, b.toPlace = q)

/-- Each word a location that meets its conditions reads lies beside what the
location selects outside frozen storage. -/
theorem wordOf_followed {l wl : Loc T} {x sel : Sel} {w : Place} (h : l.heldAt tc val st act targets = true)
    (ht : l.targetHeld tc val st act targets = true) (hx : l.select tc val st act targets = some x)
    (reads : wl ∈ l.positionReads tc) (selects : wl.select tc val st act targets = some sel)
    (hw : w ∈ sel.reach) : WordOf (PositionOwner tc val st act targets l x) x w := by
  have known : ∀ s, s ∈ positionSteps tc l.known.steps →
      (Loc.path { l.known with steps := s }).select tc val st act targets = some sel → WordOf (PositionOwner tc val st act targets l x) x w := by
    intro s mem selects
    obtain ⟨k, a, d, at_, hd, rfl⟩ := mem_positionSteps.mp mem
    refine word_of_walk (o := rootSel st act l.known.root) ?_
      (fun n => (cut_of_held h ht hx n).facts.2.1.outside) at_ hd selects hw
    intro q hq
    refine ⟨⟨.path (l.known.take k), ?_, hq⟩, ?_⟩
    · cases l <;> exact ⟨rfl, List.take_prefix _ _⟩
    have full := cut_of_held h ht hx l.known.steps.length
    rw [take_whole] at full
    obtain ⟨u, hu⟩ := selected_at_cut full
    have record : ∀ pre, pre <+: l.known.steps → ∀ p,
        pre.foldl (ovStep tc val st) (rootSel st act l.known.root) = some (.one p) →
        OwnerCut tc val st act targets l p := by
      intro pre sub p hit
      refine ⟨.path { l.known with steps := pre }, ?_, hit⟩
      cases l <;> exact ⟨rfl, sub⟩
    rw [ov_conc_fold] at hu
    rcases after_position at_ hd hq hu record with child | base
    · exact .inl child
    · exact .inr (.inr ⟨u, hu, base⟩)
  cases l with
  | path p =>
    obtain ⟨s, mem, rfl⟩ := List.mem_map.mp reads
    exact known s mem selects
  | cover a t suf crossed =>
    rcases List.mem_append.mp reads with inAnchor | below
    · obtain ⟨s, mem, rfl⟩ := List.mem_map.mp inAnchor
      exact known s mem selects
    · obtain ⟨s, mem, rfl⟩ := List.mem_map.mp below
      obtain ⟨k, a', d, at_, hd, rfl⟩ := mem_positionSteps.mp mem
      have nd : ∀ s ∈ suf, s ≠ .deref := by
        intro s hs e
        subst e
        simp only [Loc.heldAt, Bool.and_eq_true, Bool.not_eq_true'] at h
        rw [List.contains_iff_mem.mpr hs] at h
        exact absurd h.1.2 (by simp)
      have whole : suf.foldl (ovStep tc val st) (targets t) = some x := hx
      refine word_of_walk (o := targets t) ?_ (fun n => ?_) at_ hd selects hw
      · intro q hq
        refine ⟨⟨.cover a t (suf.take k) crossed, ⟨rfl, rfl, List.take_prefix _ _⟩, hq⟩, ?_⟩
        have record : ∀ pre, pre <+: suf → ∀ p,
            pre.foldl (ovStep tc val st) (targets t) = some (.one p) →
            OwnerCut tc val st act targets (.cover a t suf crossed) p :=
          fun pre sub _ hit => ⟨.cover a t pre crossed, ⟨rfl, rfl, sub⟩, hit⟩
        exact (after_position at_ hd hq whole record).imp_right Or.inl
      refine enclose_prefix (tc := tc) (v := val) (st := st) (suf.drop n) _
        (fun s hs => nd s (List.mem_of_mem_drop hs)) ?_
      rw [← List.foldl_append, List.take_append_drop, whole]
      exact (encloses_self (st := st) x).outside

/-- Each word a location that meets its conditions reads lies beside what the
location selects outside frozen storage. -/
theorem wordOf {l wl : Loc T} {x sel : Sel} {w : Place} (h : l.heldAt tc val st act targets = true)
    (ht : l.targetHeld tc val st act targets = true) (hx : l.select tc val st act targets = some x)
    (reads : wl ∈ l.positionReads tc) (selects : wl.select tc val st act targets = some sel)
    (hw : w ∈ sel.reach) : WordOf (OwnerCut tc val st act targets l) x w := by
  obtain ⟨⟨q, d, eq, cut, _⟩, beside⟩ := wordOf_followed h ht hx reads selects hw
  exact ⟨⟨q, d, eq, cut⟩, beside⟩

/-- The storage of an owner cut lies over what the location selects, where that
is outside every frozen value. -/
theorem owner_covers {l : Loc T} {x : Sel} {q : Place} (h : l.heldAt tc val st act targets = true)
    (ht : l.targetHeld tc val st act targets = true) (hx : l.select tc val st act targets = some x)
    (nf : x.inFrozen = false) (owner : OwnerCut tc val st act targets l q) : q.covers x.storage = true := by
  have use : ∀ {o : Option Sel}, Encloses o x.places x.base? → o = some (.one q) → q.covers x.storage = true := by
    intro o enc eq
    rw [eq] at enc
    have all := storage_covers enc
    cases x with
    | one a => exact all.1 a (List.mem_singleton.mpr rfl) nf
    | elems b es => exact all.2 b rfl nf
  have known : ∀ p : RPlace T, p.root = l.known.root → p.steps <+: l.known.steps →
      concretize tc val st act p = some (.one q) → q.covers x.storage = true := by
    rintro ⟨r, ss⟩ root steps sel
    have eq : l.known.take ss.length = ⟨r, ss⟩ := by
      show (⟨l.known.root, l.known.steps.take ss.length⟩ : RPlace T) = ⟨r, ss⟩
      rw [← (show r = l.known.root from root), ← List.prefix_iff_eq_take.mp (show ss <+: l.known.steps from steps)]
    have enc := (cut_of_held h ht hx ss.length).facts.2.1.outside
    rw [eq] at enc
    exact use enc sel
  obtain ⟨c, cut, sel⟩ := owner
  cases l with
  | path p =>
    cases c with
    | path p' => exact known p' cut.1 cut.2 sel
    | cover => exact cut.elim
  | cover a t suf crossed =>
    cases c with
    | path p' => exact known p' cut.1 cut.2 sel
    | cover a' t' s' crossed' =>
      obtain ⟨_, et, rest, es⟩ := cut
      have nd : ∀ s ∈ rest, s ≠ .deref := by
        intro s hs e
        subst e
        have mem : StepR.deref ∈ suf := es ▸ List.mem_append_right _ hs
        simp only [Loc.heldAt, Bool.and_eq_true, Bool.not_eq_true'] at h
        rw [List.contains_iff_mem.mpr mem] at h
        exact absurd h.1.2 (by simp)
      have start : s'.foldl (ovStep tc val st) (targets t) = some (.one q) := by
        rw [← et]
        exact sel
      have whole : (s' ++ rest).foldl (ovStep tc val st) (targets t) = some x := by
        rw [es]
        exact hx
      refine use (o := s'.foldl (ovStep tc val st) (targets t)) ?_ start
      refine enclose_prefix (tc := tc) (v := val) (st := st) rest _ nd ?_
      rw [← List.foldl_append, whole]
      exact (encloses_self (st := st) x).outside

/-- The keyed lengths table is in reach. Its proper descendants are
held, but equality with the table needs the separate layout fact. -/
theorem cut_spares {y : Sel} {z q : Place} (hz : z ∈ y.reach) (nf : z.root.isFrozen = false)
    (clear : y.clears (.one q))
    (layout : ∀ b es, y = .elems b es → b.keyed = true → q ≠ b.below [Layout.lengths]) :
    z.covers q = false := by
  refine Bool.eq_false_iff.mpr fun cov => ?_
  have no : y.holds q = false := clear ((ov_frozen_covers cov).trans nf)
  apply Bool.eq_false_iff.mp no
  cases y with
  | one p => exact Bool.or_eq_true_iff.mpr (.inl (List.any_eq_true.mpr ⟨z, hz, cov⟩))
  | elems b es =>
    rcases ov_reach_elems.mp (show z ∈ ovReach (some (.elems b es)) from hz) with mem | ⟨map, rfl⟩
    · exact Bool.or_eq_true_iff.mpr (.inl (List.any_eq_true.mpr ⟨z, mem, cov⟩))
    · simp [Sel.holds, map, cov, layout b es rfl map]

/-- A range at the end of the known path keeps its base protected even
when the cover's target is in frozen storage. For a shared target the
opposing walk starts inside the same anchor. -/
theorem anchor_spares {entry : Store} {pr : Query T → Bool} (facts : RowFacts tc pr val entry st act)
    {l r : Loc T} {u y : Sel}
    (hj : judgeLoc tc pr l r = .disjoint ∨ judgeLoc tc pr r l = .disjoint)
    (hl : l.heldAt tc val st act targets = true) (tl : l.targetHeld tc val st act targets = true)
    (hr : r.heldAt tc val st act targets = true) (tr : r.targetHeld tc val st act targets = true)
    (hu : concretize tc val st act l.known = some u) (hy : r.select tc val st act targets = some y) :
    ∀ z ∈ y.reach, ∀ b ∈ u.base?, z.strikes b = false := by
  have path : (Loc.path l.known).heldAt tc val st act targets = true := by
    cases l with
    | path => exact hl
    | cover => exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hl).1).1
  have before (sep : separatedBefore tc pr l.known r.known = true ∨
      separatedBefore tc pr r.known l.known = true) : u.Apart y := by
    have left := cut_of_held path rfl (x := u) hu
    have right := cut_of_held hr tr hy
    rcases sep with h | h
    · obtain ⟨n, j⟩ := separated_judge h
      exact facts.disjoint (left n) (right n) j
    · obtain ⟨n, j⟩ := separated_judge h
      exact (facts.disjoint (right n) (left n) j).swap
  cases l with
  | path p =>
    rcases hj with h | h
    · exact (locationsApart facts h hl hr tl tr hu hy).2.2
    · exact (locationsApart facts h hr hl tr tl hy hu).2.1
  | cover a t s mark =>
    cases r with
    | path =>
      exact (before (.inl (hj.elim (separated_of (by simp)) (separated_of (by simp))))).2.2
    | cover a' t' s' mark' =>
      by_cases eq : t = t'
      · subst t'
        have held : (Loc.cover a t s' mark).heldAt tc val st act targets = true := by
          simp only [Loc.heldAt, Bool.and_eq_true] at hr ⊢
          exact ⟨⟨path, hr.1.2⟩, hr.2⟩
        have cut := cut_of_held held tl (x := y) hy a.steps.length
        rw [show (Loc.cover a t s' mark).known.take a.steps.length = a from take_whole a] at cut
        have enc := cut.facts.2.1.outside
        change concretize tc val st act a = some u at hu
        rw [hu] at enc
        have sibs : SibsO (some u) := by
          rw [ov_conc_fold] at hu
          have start := (ov_root_sibs (act := act) facts.ranges a.root).1
          cases hit : rootSel st act a.root with
          | none => rw [hit, ov_none] at hu; cases hu
          | some sel =>
            rw [hit] at start hu
            have ok := ov_sibs_fold (tc := tc) (val := val) facts.ranges a.steps start
            rwa [hu] at ok
        intro z hz b hb
        refine ov_outside_of fun nf => Bool.eq_false_iff.mpr fun over => ?_
        have le := (ov_covers_iff.mp over).2.length_le
        cases u with
        | one => cases hb
        | elems base es =>
          have sameBase : base = b := Option.some.inj hb
          subst base
          rcases reach_under enc z hz nf with ⟨p, hp, cov⟩ | ⟨c, _, same, _, rfl⟩
          · have len := (ov_covers_iff.mp cov).2.length_le
            rw [ov_cell_depth sibs hp] at len
            change b.path.length + 2 ≤ z.path.length at len
            omega
          · cases same
            simp [Place.below] at le
            exact Nat.not_succ_le_self _ le
      · have ne := Ne.symm eq
        simp only [judgeLoc, beq_iff_eq, eq, ne, ite_false] at hj
        exact (before (hj.imp (separated_of (by simp)) (separated_of (by simp)))).2.2

/-- The exceptional reach of a keyed selection cannot be the descriptor
owner. Its table holds every proper child. If the walk ends in a range,
the comparison protects the base itself. -/
theorem position_spares {x y : Sel} {z q : Place} {l : Loc T}
    (hz : z ∈ y.reach) (nf : z.root.isFrozen = false) (apart : x.Apart y)
    (cuts : ∀ p, OwnerCut tc val st act targets l p → y.clears (.one p))
    (anchor : ∀ u, concretize tc val st act l.known = some u →
      ∀ b ∈ u.base?, z.strikes b = false)
    (owner : PositionOwner tc val st act targets l x q) : z.covers q = false := by
  rcases owner with ⟨cut, ⟨i, tail, child⟩ | ⟨b, mem, rfl⟩ | ⟨u, hit, b, mem, rfl⟩⟩
  · by_cases frozen : q.root.isFrozen = true
    · exact Bool.eq_false_iff.mpr fun cov =>
        Bool.false_ne_true (nf.symm.trans ((ov_frozen_covers cov).symm.trans frozen))
    have nq := Bool.eq_false_iff.mpr frozen
    refine cut_spares hz nf (cuts q cut) ?_
    rintro b es rfl key eq
    have no := cuts _ child nq
    have ne : q.below (i :: tail) ≠ q := by
      intro same
      have len := congrArg (fun p : Place => p.path.length) same
      simp [Place.below] at len
    apply Bool.eq_false_iff.mp no
    change (Sel.elems b es).holds (q.below (i :: tail)) = true
    simp [Sel.holds, key, ← eq, ne, ov_covers_below]
  · exact ov_unfrozen nf (apart.2.2 z hz b mem)
  · exact ov_unfrozen nf (anchor u hit b mem)

/-- A writer below the word is excluded separately. Every strict
ancestor of the word covers the owner selected at the cut. -/
theorem word_apart {cut : Place → Prop} {x : Sel} {w z : Place} (word : WordOf cut x w)
    (spares : ∀ q, cut q → z.covers q = false)
    (notUnder : w.covers z = false) : w.overlaps z = false := by
  obtain ⟨q, d, rfl, owner⟩ := word.storage
  refine Bool.or_eq_false_iff.mpr ⟨notUnder, ?_⟩
  cases over : z.covers (q.below [d]) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨root, pre⟩ := ov_covers_iff.mp over
    -- A place over the word, and not the word, is over the storage.
    have above : z.covers q = true := by
      rcases Nat.lt_or_ge q.path.length z.path.length with long | short
      · have le : (q.below [d]).path.length ≤ z.path.length := by
          simp only [Place.below, List.length_append, List.length_cons, List.length_nil]
          omega
        have whole : z.path = (q.below [d]).path := pre.eq_of_length (Nat.le_antisymm pre.length_le le)
        rw [ov_covers_iff.mpr ⟨root.symm, whole ▸ List.prefix_refl _⟩] at notUnder
        cases notUnder
      · exact ov_covers_iff.mpr ⟨root, List.prefix_of_prefix_length_le pre ⟨[d], rfl⟩ short⟩
    exact Bool.eq_false_iff.mp (spares q owner) above

end ViewsProof
end Kernel
