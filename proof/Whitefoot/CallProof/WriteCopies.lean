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
    simp [WholeCells, Machine.start]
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
    rw [List.find?_cons, List.find?_cons, tail]
    cases e
    simp only [eq]

private theorem redirect_path (whole : WholeCells r) (ok : Redirects r) (q : Place) :
    (q.redirectBy r).path = q.path := by
  unfold Place.redirectBy
  cases found : r.find? (fun (x, _) => x.covers q) with
  | none => rfl
  | some e =>
    have mem := List.mem_of_find?_eq_some found
    obtain ⟨empty, plain⟩ := whole e mem
    have hit : e.1.covers q = true := List.find?_some found
    have covers : e.1.toPlace.covers q = true := by
      by_contra miss
      simp [CellPlaces.covers, CellPlaces.below, miss] at hit
    simp [CellPlaces.below, covers, empty, plain, (ok.copies e mem).2]

/-- Keep the first matching destination, even if another iteration
also has a copy of the same source. Only the suffix changes. -/
theorem listed_image {allow : Prop} {x : Place} (whole : WholeCells r)
    (image : Physical.Image r allow p x) :
    ∃ q, Physical.Image r allow p q ∧ q.covers x = true ∧ q.path = p.path := by
  cases image with
  | plain out => exact ⟨p, .plain out, ov_covers_refl _, rfl⟩
  | copy permitted ok d below outside inside =>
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
    refine ⟨p.redirectBy r, .copy permitted ok p (ov_covers_refl _) out (same ▸ inside),
      ov_covers_iff.mpr ⟨same, ?_⟩, path⟩
    rw [path, redirect_path whole ok d]
    exact sub

theorem selected_ancestor {Q : Type} {views : SourcePt → SiteView Q}
    {den : Machine SourcePt → Frame SourcePt → PlaceReading Q}
    {st : Strand SourcePt} {g : Frame SourcePt} {members cells next} {i : Nat} {key : Q}
    (reach : Reaches c env (Machine.start c) m) (site : AtSite c m st g members cells next)
    (selected : physical c views den m g i key p) (cover : p.covers d = true) :
    ∃ original q, den m g i key original ∧ physical c views den m g i key q ∧
      q.covers d = true ∧ q.path = original.path ∧
      Physical.Image st.redirect (Physical.Ordinary (views g.point) cells.length i key) original q := by
  unfold physical Physical.atLaunch at selected ⊢
  rw [starterRedirect_at reach site, cellCount_at site] at selected ⊢
  obtain ⟨original, at_, image⟩ := selected
  have whole := whole_redirects reach st (List.mem_of_find?_eq_some site.1)
  obtain ⟨q, actual, above, path⟩ := listed_image whole image
  exact ⟨original, q, at_, ⟨original, at_, actual⟩, ov_covers_trans above cover, path, actual⟩

theorem LayerRecord.write_selection {Q T : Type} [DecidableEq T]
    {view : LaunchReading SourcePt Q T} {end_ now : Machine SourcePt}
    {st : Strand SourcePt} {g : Frame SourcePt} {members cells next}
    {y s : StrandId} {k : MemberKey} {a : Access}
    (record : LayerRecord c env view end_ m now g y s k a)
    (reach : Reaches c env (Machine.start c) m) (site : AtSite c m st g members cells next)
    (write : a.writes = true) (out : ¬ OwnRoot y a.place.root) :
    ∃ u ∈ ((view.views g.point).member k.index).accesses, u.own = false ∧ u.use.writes = true ∧
      (u.place = none ∨ ∃ key original q, u.place = some key ∧
        launchDenotes view m g k.index key original ∧
        physical c view.views (launchDenotes view) m g k.index key q ∧ q.covers a.place = true ∧
        q.path = original.path ∧
        Physical.Image st.redirect (Physical.Ordinary (view.views g.point) cells.length k.index key) original q) := by
  obtain ⟨_, u, mem, own, writes, hit⟩ := (record.actual.ofWrite write).resolve_left out
  refine ⟨u, mem, own, writes write, ?_⟩
  rcases hit with unknown | ⟨key, p, place, selected, cover⟩
  · exact .inl unknown
  obtain ⟨original, q, data⟩ := selected_ancestor (views := view.views) (den := launchDenotes view)
    reach site selected cover
  exact .inr ⟨key, original, q, place, data⟩

#print axioms LayerRecord.write_selection
#print axioms selected_ancestor
#print axioms whole_redirects
#print axioms listed_image

end Kernel.CallProof
