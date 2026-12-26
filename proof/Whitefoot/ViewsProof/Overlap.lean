import Whitefoot.Realize
import Whitefoot.OwnProofs.RowComparison

/-!
# OWN-7's judgment at the paths chapter 9 names

`Realize.lean` states `ResolvedOverlapSoundAt`; `resolvedOverlapAt` proves it
from the cell laws, the truth of the state's answers and the form of the
references the running frames hold. An exact pair is part L4's comparison of
two paths. Two summaries of one target are two walks from the one selection
the target is; any other pair with a summary is separated in the known
prefixes, which enclose what the locations select.
-/

namespace Kernel
namespace ViewsProof

open Joins RowComparison

variable {T : Type} [DecidableEq T] {tc : TypeCells T} {val : Valuation} {st : Store} {act : ActId}
  {pr : Query T → Bool} {targets : Nat × String → Option Sel}

omit [DecidableEq T] in
theorem fold_none (tc : TypeCells T) (val : Valuation) (st : Store) (ss : List (StepR T)) :
    ss.foldl (fun acc s => acc.bind fun sel => selStep tc val st sel s) (none : Option Sel) = none := by
  induction ss with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- Steps that meet their bounds and shapes are taken as a formation takes
them. -/
theorem stepsFrom_of_held {ss : List (StepR T)} {sel x : Sel} (h : stepsHeld tc val st sel ss = true)
    (hx : ss.foldl (fun acc s => acc.bind fun z => selStep tc val st z s) (some sel) = some x) :
    stepsFrom tc val st sel ss = some x := by
  induction ss generalizing sel with
  | nil => exact hx
  | cons s ss ih =>
    simp only [stepsHeld, Bool.and_eq_true] at h
    obtain ⟨⟨bound, shape⟩, rest⟩ := h
    simp only [List.foldl_cons, Option.bind_some] at hx
    cases e : selStep tc val st sel s with
    | none => rw [e, fold_none] at hx; cases hx
    | some y =>
      rw [e] at hx rest
      have formed : formationStep tc val st sel s = some y := by
        simp [formationStep, bound, shape, e]
      unfold stepsFrom
      simp only [List.foldl_cons, Option.bind_some, formed]
      exact ih rest hx

theorem noDeref {p : RPlace T} (h : p.hasDeref = false) : ∀ s ∈ p.steps, s ≠ .deref := by
  intro s hs e
  subst e
  have mem := List.contains_iff_mem.mpr hs
  unfold RPlace.hasDeref at h
  rw [mem] at h
  cases h

/-- What a location that meets its conditions selects lies under every cut of
its known prefix. -/
theorem cut_of_held {l : Loc T} {x : Sel} (h : l.heldAt tc val st act targets = true)
    (ht : l.targetHeld tc val st act targets = true) (hx : l.select tc val st act targets = some x) (n : Nat) :
    Cut tc val st act (l.known.take n) x := by
  have whole : ∃ a : RPlace T, a = l.known ∧ a.heldAt tc val st act = true ∧
      EnclosesIn st (concretize tc val st act a) x.places x.base? := by
    cases l with
    | path p =>
      refine ⟨p, rfl, h, ?_⟩
      have e : concretize tc val st act p = some x := hx
      rw [e]
      exact encloses_self x
    | cover a t suffix _ =>
      simp only [Loc.heldAt, Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨⟨ha, nd⟩, steps⟩ := h
      refine ⟨a, rfl, ha, ?_⟩
      cases e : targets t with
      | none => simp [Loc.targetHeld, e] at ht
      | some sel =>
        simp only [Loc.targetHeld, e, Option.any_some, Bool.and_eq_true] at ht
        simp only [e, Option.all_some] at steps
        simp only [Loc.select, e] at hx
        have nd' : .deref ∉ suffix := by
          intro mem
          rw [List.contains_iff_mem.mpr mem] at nd
          cases nd
        exact encloses_steps nd' (stepsFrom_of_held steps hx) (cover_iff.mp ht.2)
  obtain ⟨a, rfl, held, enc⟩ := whole
  simp only [RPlace.heldAt, Bool.and_eq_true, Bool.not_eq_true'] at held
  refine ⟨.cover l.known (0, "") [] {}, noDeref held.1.1, ?_, rfl, List.take_prefix _ _⟩
  exact Bool.and_eq_true_iff.mpr ⟨cover_iff.mpr enc, Bool.and_eq_true_iff.mpr ⟨held.1.2, held.2⟩⟩

private theorem rooted {r : SRoot} {z : Sel}
    (h : (∀ w ∈ z.places, w.root.isFrozen = false → RootOK act r w.root) ∧
      ∀ b ∈ z.base?, b.root.isFrozen = false → RootOK act r b.root) (a : Place)
    (ha : a ∈ z.places ∨ z.base?.map RunBase.toPlace = some a) (nf : a.root.isFrozen = false) : RootOK act r a.root := by
  rcases ha with ha | ha
  · exact h.1 a ha nf
  · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp ha
    exact h.2 b hb nf

/-- Where the judgment separates two paths, what lies under a cut of one is
apart from what lies under a cut of the other, the number of selected entries
included. -/
theorem cutsApart (cells : LawfulCells tc)
    (answers : ∀ q, pr q = true → q.holds tc val st act = true) (held : heldWellFormed st act = true)
    {p q : RPlace T} {x y : Sel} (hx : Cut tc val st act p x) (hy : Cut tc val st act q y)
    (hj : judge tc pr p q = .disjoint) : ApartAt x y := by
  have ranges : rangesWellFormed st = true := (Bool.and_eq_true_iff.mp held).2
  obtain ⟨_, ex, ox⟩ := hx.facts
  obtain ⟨_, ey, oy⟩ := hy.facts
  obtain ⟨a, ha⟩ := present ex
  obtain ⟨b, hb⟩ := present ey
  rw [ha] at ex
  rw [hb] at ey
  unfold judge at hj
  split at hj
  · rename_i hr
    have eq := beq_iff_eq.mp hr
    rw [ov_conc_fold] at ha hb
    rw [← eq] at hb oy
    have start := ov_root_sibs (act := act) ranges p.root
    have h := ov_besideFrom cells answers ranges hj start.1 (fun _ => start.2) ox oy
    rw [ha, hb] at h
    exact apart_under (apart_of_walk h) ex.outside ey.outside
  split at hj
  · rename_i hr
    have outside := (Bool.and_eq_true_iff.mp held).1
    exact apart_of_roots fun a ha b hb nfa nfb =>
      ov_rootOK_apart (ov_rootsApartFor hr).1 (rooted (hx.roots outside) a ha nfa) (rooted (hy.roots outside) b hb nfb)
  split at hj
  · rename_i says
    exact apart_under (query_apart (answers _ says) ha hb) ex.outside ey.outside
  · contradiction

/-- OWN-7 for two locations that meet their conditions: where the judgment
separates them, what they reach does not overlap outside a frozen value: what they select, and for
selected entries the map's numbers, where their length is (`Sel.reach`). -/
theorem locationsApart (cells : LawfulCells tc)
    (answers : ∀ q, pr q = true → q.holds tc val st act = true) (held : heldWellFormed st act = true)
    {l r : Loc T} (hj : judgeLoc tc pr l r = .disjoint)
    (hl : l.heldAt tc val st act targets = true) (hr : r.heldAt tc val st act targets = true)
    (tl : l.targetHeld tc val st act targets = true) (tr : r.targetHeld tc val st act targets = true)
    {x y : Sel} (hx : l.select tc val st act targets = some x) (hy : r.select tc val st act targets = some y) :
    ∀ p ∈ x.reach, ∀ q ∈ y.reach, p.clashes q = false := by
  have ranges : rangesWellFormed st = true := (Bool.and_eq_true_iff.mp held).2
  have whole (n : Loc T) : n.known.take n.known.steps.length = n.known := by
    simp [RPlace.take]
  have before (h : separatedBefore tc pr l.known r.known = true) : ApartAt x y :=
    cutsApart cells answers held (cut_of_held hl tl hx _) (cut_of_held hr tr hy _)
      (beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2)
  have before' (h : separatedBefore tc pr r.known l.known = true) : ApartAt y x :=
    cutsApart cells answers held (cut_of_held hr tr hy _) (cut_of_held hl tl hx _)
      (beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2)
  cases l with
  | path p =>
    cases r with
    | path q =>
      have a := cut_of_held hl tl hx p.steps.length
      have b := cut_of_held hr tr hy q.steps.length
      rw [show (Loc.path p).known.take p.steps.length = p from whole (.path p)] at a
      rw [show (Loc.path q).known.take q.steps.length = q from whole (.path q)] at b
      exact (cutsApart cells answers held a b hj).1
    | cover b u s' _ =>
      have sep : separatedBefore tc pr b p = true := by
        by_cases h : separatedBefore tc pr b p = true
        · exact h
        · simp [judgeLoc, h] at hj
      exact (before' sep).swap.1
  | cover a t s _ =>
    cases r with
    | path q =>
      have sep : separatedBefore tc pr a q = true := by
        by_cases h : separatedBefore tc pr a q = true
        · exact h
        · simp [judgeLoc, h] at hj
      exact (before sep).1
    | cover b u s' _ =>
      by_cases eq : t = u
      · subst u
        simp only [judgeLoc, beq_self_eq_true, ite_true] at hj
        cases e : targets t with
        | none => simp [Loc.targetHeld, e] at tl
        | some sel =>
          simp only [Loc.targetHeld, e, Option.any_some, Bool.and_eq_true] at tl
          simp only [Loc.heldAt, e, Option.all_some, Bool.and_eq_true] at hl hr
          simp only [Loc.select, e] at hx hy
          have start : SibsO (some sel) ∧ NodupO (some sel) := by
            cases sel with
            | one => exact ⟨trivial, trivial⟩
            | elems c es => exact ov_range_ok (r := c.root) (keys := []) tl.1
          have ex := stepsFrom_of_held hl.2 hx
          have ey := stepsFrom_of_held hr.2 hy
          obtain ⟨ax, ox⟩ := ov_stepsFrom ex (shaped ex)
          obtain ⟨ay, oy⟩ := ov_stepsFrom ey (shaped ey)
          have apart := ov_walkFrom cells answers ranges hj start.1 (fun _ => start.2) ox oy
          rw [ax, ay] at apart
          exact apart.1
      · have sep : separatedBefore tc pr a b = true := by
          by_cases h : separatedBefore tc pr a b = true
          · exact h
          · simp [judgeLoc, eq, h] at hj
        exact (before sep).1

variable {K C P : Type} [Code C P]

theorem mem_places {g : Sel → List Place} {o : Option Sel} {p : Place} (h : p ∈ (o.map g).getD []) :
    ∃ x, o = some x ∧ p ∈ g x := by
  cases o with
  | none => cases h
  | some x => exact ⟨x, rfl, h⟩

/-- `ResolvedOverlapSoundAt` of a machine whose cells are lawful, whose
state's answers are true and whose running frames hold well-formed
references. -/
theorem resolvedOverlapAt {c : C} {env : Env} {r : Realization T P} {m : Machine P}
    (cells : ∀ fn i, LawfulCells (r.states fn i).tc) (answers : AnswersHoldAt c env r m)
    (held : ReferencesHeldAt c env m) : ResolvedOverlapSoundAt c env r m := by
  intro s st fr fn i a b run site hj ha hb p hp q hq
  unfold OverlapAt.disjoint at hj
  unfold Realization.standsAt at ha hb
  unfold Realization.placesAt OverlapAt.places at hp hq
  cases ea : (r.states fn i).resolve a with
  | none => simp [ea] at hj
  | some la =>
    cases eb : (r.states fn i).resolve b with
    | none => simp [ea, eb] at hj
    | some lb =>
      simp only [ea, eb, beq_iff_eq] at hj
      simp only [ea, Option.any_some, Bool.and_eq_true] at ha
      simp only [eb, Option.any_some, Bool.and_eq_true] at hb
      simp only [ea, Option.bind_some] at hp
      simp only [eb, Option.bind_some] at hq
      obtain ⟨x, hx, px⟩ := mem_places hp
      obtain ⟨y, hy, qy⟩ := mem_places hq
      exact locationsApart (cells fn i) (fun q hq => answers s st fr fn i q run site hq) (held s st fr run)
        hj ha.1 hb.1 ha.2 hb.2 hx hy p (Sel.places_reach px) q (Sel.places_reach qy)

end ViewsProof
end Kernel
