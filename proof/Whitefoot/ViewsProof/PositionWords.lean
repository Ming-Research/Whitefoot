module

public import Whitefoot.ViewsProof.Overlap
public import Whitefoot.ViewsProof.Positions

/-!
# Where the words a location's positions read lie

Each word `Loc.positionReads` lists for a location (`head`, `cap` or a run's
boundaries) belongs to a storage that what the location selects lies in:
every place it selects, and the base of its range where it selects none, lies
at or under that storage, and no selected place overlaps the word, which
stands beside the slots (`wordOf`). So a place apart from everything the
location selects, and at or under none of its words, overlaps none of its
words (`word_apart`): a place over a word covers the word's whole storage.
-/

@[expose] public section


namespace Kernel
namespace ViewsProof

open Joins RowComparison

variable {T : Type} {tc : TypeCells T} {val : Valuation} {st : Store} {act : ActId}
  {targets : Nat × String → Option Sel}

/-- Where a word `w` lies that a location selecting `x` is found through: it
is a word `d` of a storage `q` that `x` lies in, beside what `x` selects. -/
structure WordOf (x : Sel) (w : Place) : Prop where
  storage : ∃ (q : Place) (d : Nat), w = q.below [d] ∧ (∀ z ∈ x.reach, q.covers z = true) ∧
    ∀ b ∈ x.base?, q.covers b = true
  beside : ∀ z ∈ x.reach, z.overlaps w = false

theorem reach_under {o : Option Sel} {x : Sel} (h : Encloses o x.places x.base?) :
    ∀ z ∈ x.reach, (∃ p, ovCell o p ∧ p.covers z = true) ∨
      ∃ (b : RunBase) (es : List Place), o = some (.elems b es) ∧ b.keyed = true ∧
        z = b.below [Layout.lengths] := by
  intro z hz
  cases x with
  | one p => exact .inl (h.1 z hz)
  | elems b es =>
    rcases ov_reach_elems.mp (show z ∈ ovReach (some (.elems b es)) from hz) with mem | ⟨map, rfl⟩
    · exact .inl (h.1 z mem)
    · rcases h.2 b rfl with ⟨p, hp, cov⟩ | ⟨base, es', eq, hp, hk⟩
      · exact .inl ⟨p, hp, ov_covers_trans cov (ov_covers_below _ _)⟩
      · exact .inr ⟨base, es', eq, hk.trans map, by rw [hp]⟩

/-- A storage at which a walk stands is over all the walk then selects. -/
theorem storage_covers {q : Place} {x : Sel} (h : Encloses (some (.one q)) x.places x.base?) :
    (∀ z ∈ x.reach, q.covers z = true) ∧ ∀ b ∈ x.base?, q.covers b = true := by
  constructor
  · intro z hz
    rcases reach_under h z hz with ⟨p, hp, cov⟩ | ⟨_, _, e, _⟩
    · rwa [ov_cell_one.mp hp] at cov
    · cases e
  · intro b hb
    rcases h.2 b hb with ⟨p, hp, cov⟩ | ⟨_, _, e, _, _⟩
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
    ∀ z ∈ x.reach, z.overlaps (q.below [d]) = false := by
  have word := word_index hd
  -- A run of slots is no selection of a map's entries.
  have run : ∀ (start : Nat) {sub : Subscript} {hh cc : Nat} {offs : List Nat},
      Encloses (some (.elems (q.run.advance start) (slotPlaces sub q hh cc offs))) x.places x.base? →
      ∀ z ∈ x.reach, z.overlaps (q.below [d]) = false := by
    intro start sub hh cc offs h z hz
    rcases reach_under h z hz with ⟨p, hp, cov⟩ | ⟨b, _, e, map, _⟩
    · rcases ov_cell_elems.mp hp with mem | ⟨map, _⟩
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp mem
        exact slot_beside (rest := [_]) word.1.symm cov
      · cases map
    · cases e
      cases map
  have nothing : Encloses none x.places x.base? → ∀ z ∈ x.reach, z.overlaps (q.below [d]) = false := by
    intro h z hz
    rcases reach_under h z hz with ⟨_, hp, _⟩ | ⟨_, _, e, _⟩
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
      intro z hz
      have h : Encloses (some (.one (q.below (Layout.slotPath ((tc.subscript t).slot hh c (val i))))))
          x.places x.base? := h
      exact slot_beside (rest := [_]) word.1.symm ((storage_covers h).1 z hz)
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
    intro z hz
    exact slot_beside (rest := []) word.2.symm ((storage_covers h).1 z hz)
  | deref => cases hd
  | field _ => cases hd
  | payload _ _ => cases hd
  | key _ => cases hd
  | keys _ => cases hd

/-- A word read along a walk of steps, each cut of which stands over what the
walk selects. -/
theorem word_of_walk {ss : List (StepR T)} {o : Option Sel} {x sel : Sel} {k d : Nat} {s : StepR T} {last : Bool}
    (cuts : ∀ n, Encloses ((ss.take n).foldl (ovStep tc val st) o) x.places x.base?)
    (at_ : ss[k]? = some s) (hd : d ∈ s.positionWords tc last)
    (selects : (ss.take k ++ [StepR.measure d]).foldl (ovStep tc val st) o = some sel) {w : Place}
    (hw : w ∈ sel.reach) : WordOf x w := by
  have notLen := (word_index hd).2
  rw [List.foldl_append] at selects
  have here := cuts k
  have after := cuts (k + 1)
  rw [List.take_add_one, at_, List.foldl_append] at after
  cases e : (ss.take k).foldl (ovStep tc val st) o with
  | none => rw [e] at selects; cases selects
  | some base =>
    rw [e] at selects here after
    have selects : selStep tc val st base (.measure d) = some sel := selects
    cases base with
    | elems b es =>
      have no : (d == Layout.len && b.keyed) = false := by rw [beq_false_of_ne notLen, Bool.false_and]
      simp [selStep, no] at selects
    | one q =>
      cases selects
      cases List.mem_singleton.mp hw
      have after : Encloses (selStep tc val st (.one q) s) x.places x.base? := after
      exact ⟨⟨q, d, rfl, storage_covers here⟩, step_beside hd after⟩

variable [DecidableEq T]

/-- Each word a location that meets its conditions reads lies beside what the
location selects, in a storage that holds all of it. -/
theorem wordOf {l wl : Loc T} {x sel : Sel} {w : Place} (h : l.heldAt tc val st act targets = true)
    (ht : l.targetHeld tc val st act targets = true) (hx : l.select tc val st act targets = some x)
    (reads : wl ∈ l.positionReads tc) (selects : wl.select tc val st act targets = some sel)
    (hw : w ∈ sel.reach) : WordOf x w := by
  have known : ∀ s, s ∈ positionSteps tc l.known.steps →
      (Loc.path { l.known with steps := s }).select tc val st act targets = some sel → WordOf x w := by
    intro s mem selects
    obtain ⟨k, a, d, at_, hd, rfl⟩ := mem_positionSteps.mp mem
    exact word_of_walk (o := rootSel st act l.known.root) (fun n => (cut_of_held h ht hx n).facts.2.1) at_ hd
      selects hw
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
      refine word_of_walk (o := targets t) (fun n => ?_) at_ hd selects hw
      refine enclose_prefix (tc := tc) (v := val) (st := st) (suf.drop n) _
        (fun s hs => nd s (List.mem_of_mem_drop hs)) ?_
      rw [← List.foldl_append, List.take_append_drop, whole]
      exact encloses_self x

/-- What is apart from everything a location selects, and at or under none of
the word `w` it reads, does not overlap that word. -/
theorem word_apart {x y : Sel} {w z : Place} (word : WordOf x w) (apart : x.Apart y) (hz : z ∈ y.reach)
    (notUnder : w.covers z = false) : w.overlaps z = false := by
  obtain ⟨q, d, rfl, under, base⟩ := word.storage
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
    cases x with
    | one p =>
      have own : p ∈ (Sel.one p).reach := List.mem_singleton.mpr rfl
      have no := (Bool.or_eq_false_iff.mp (apart.1 p own z hz)).2
      rw [ov_covers_trans above (under p own)] at no
      cases no
    | elems b es =>
      have no := apart.2.2 z hz b rfl
      rw [ov_covers_trans above (base b rfl)] at no
      cases no

end ViewsProof
end Kernel
