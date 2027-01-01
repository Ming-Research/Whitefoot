module

public import Whitefoot.CallProof.CopyOrigins
public import Whitefoot.CallProof.PhysicalLaunch
public import Whitefoot.CallProof.MemberHistory

/-! # The image of the listed ancestor in an inherited copy [PAR-4, WAIT-2] -/

@[expose] public section


namespace Kernel.CallProof

open JoinProtection

variable {c : Started SiteCode} {env : Env} {m : Machine SourcePt}

def WholeJoins (m : Machine SourcePt) : Prop :=
  ∀ s x, m.strand? s = some x → ∀ ids cells next, x.mode = .joining ids cells next →
    ∀ cl ∈ cells, cl.cell.path = [] ∧ cl.elements = none

private theorem whole_joins (reach : Reaches c env (Machine.start c) m) : WholeJoins m := by
  refine reaches_invariant WholeJoins ?_ ?_ reach
  · intro s x look ids cells next mode
    rw [(SerialJoins.start_strand look).1] at mode
    cases mode
  intro a b src past ih step s x look ids cells next mode cl mem
  rcases SerialJoins.records past step look with
    same | ⟨y, rfl, old, _, entered⟩ | ⟨_, _, _, never⟩ | ⟨run, _⟩
  · exact ih s x same ids cells next mode cl mem
  · rcases entered ids cells next mode with ⟨_, eq⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, row, how⟩
    · exact ih _ y old ids cells next (eq.symm.trans mode) cl mem
    rcases how with ⟨rfl, _⟩ | ⟨_, rfl, _⟩
    · simp at mem
    obtain ⟨_, _, _, listed, _⟩ := SiteCode.launch_row (c := c.code) row
    rw [listed] at mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    exact ⟨rfl, rfl⟩
  · exact (never ids cells next mode).elim
  · cases run.symm.trans mode

def WholeCells (r : List (CellPlaces × Place)) : Prop :=
  ∀ e ∈ r, e.1.path = [] ∧ e.1.elements = none

theorem whole_redirects (reach : Reaches c env (Machine.start c) m) :
    ∀ z ∈ m.strands, WholeCells z.redirect := by
  refine reaches_invariant (fun a => ∀ z ∈ a.strands, WholeCells z.redirect) ?_ ?_ reach
  · intro z hz
    cases List.mem_singleton.mp hz
    simp [WholeCells]
  intro a b src past ih step z hz
  rcases HeldLive.stepRecords step with ⟨x, X, get, _, now, fol, all⟩ | same
  · have prior := ih x (List.mem_of_find?_eq_some get)
    rcases all z hz with was | rfl | born
    · exact ih z was
    · rw [fol.same.redirect]
      exact prior
    rcases born.layer with empty | ⟨ids, cells, next, mode, shape⟩
    · simp [empty, WholeCells]
    rw [ReplayPlaces.redirectOf, fol.same.redirect] at shape
    rw [shape]
    intro e mem
    rcases List.mem_append.mp mem with fresh | old
    · obtain ⟨i, hi, rfl⟩ := (inLayer (z := z.id) (cells := cells)).mp fresh
      exact whole_joins (past.tail step) _ X now ids cells next mode _ (List.getElem_mem hi)
    · exact prior e old
  · rw [same] at hz
    exact ih z hz

variable {r : List (CellPlaces × Place)} {p d : Place}

private theorem same_entry (whole : WholeCells r) (root : d.root = p.root) :
    r.find? (fun (x, _) => x.covers p) = r.find? (fun (x, _) => x.covers d) := by
  induction r with
  | nil => rfl
  | cons e r ih =>
    obtain ⟨empty, plain⟩ := whole e (by simp)
    have tail := ih fun t mem => whole t (List.mem_cons_of_mem _ mem)
    have eq : e.1.covers p = e.1.covers d := by
      simp [CellPlaces.covers, CellPlaces.below, Place.covers, empty, plain, root]
      split <;> rfl
    rw [List.find?_cons, List.find?_cons, tail]
    cases e
    simp only [eq]

private theorem redirect_path (whole : WholeCells r) (ok : Redirects r) (q : Place) :
    (q.redirectBy r).path = q.path := by
  unfold Place.redirectBy
  cases found : r.find? (fun (x, _) => x.covers q) with
  | none => rfl
  | some e =>
    obtain ⟨cell, copy⟩ := e
    have mem := List.mem_of_find?_eq_some found
    obtain ⟨empty, plain⟩ := whole (cell, copy) mem
    have hit := List.find?_some found
    change cell.covers q = true at hit
    have covers : cell.toPlace.covers q = true := by
      refine Classical.byContradiction fun miss => ?_
      simp [CellPlaces.covers, CellPlaces.below, miss] at hit
    have path : copy.path = [] := (ok.copies _ mem).2
    change cell.path = [] at empty
    change cell.elements = none at plain
    simp [CellPlaces.below, covers, empty, plain, path]

/-- Keep the first matching destination, even if another iteration
also has a copy of the same source. Only the suffix changes. -/
theorem listed_image {allow : Prop} {x : Place} (whole : WholeCells r)
    (image : Physical.Image r allow p x) :
    ∃ q, Physical.Image r allow p q ∧ q.covers x = true ∧ q.path = p.path := by
  cases image with
  | plain out => exact ⟨p, .plain out, ov_covers_refl _, rfl⟩
  | copy permitted ok d below outside inside ordinary =>
    obtain ⟨root, sub⟩ := ov_covers_iff.mp below
    have same : (d.redirectBy r).root = (p.redirectBy r).root := by
      unfold Place.redirectBy
      rw [same_entry whole root]
      cases r.find? (fun (x, _) => x.covers d) with
      | none => exact root
      | some => rfl
    have out : p.outsideCopies = true := by
      unfold Place.outsideCopies at outside ⊢
      rwa [root] at outside
    have path := redirect_path whole ok p
    refine ⟨p.redirectBy r, .copy permitted ok p (ov_covers_refl _) out (same ▸ inside)
      (by rwa [root] at ordinary),
      ov_covers_iff.mpr ⟨same, ?_⟩, path⟩
    rw [path, redirect_path whole ok d]
    exact sub

#print axioms listed_image

end Kernel.CallProof
