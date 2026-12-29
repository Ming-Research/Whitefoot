import Whitefoot.CallProof.MemberRoots
import Whitefoot.StatementCover
import Whitefoot.PhysicalReading

/-! # A copy's numbered entry survives the end of its activation [WAIT-2] -/

namespace Kernel.CallProof

open JoinProtection

variable {c : Started SiteCode} {env : Env} {m n : Machine SourcePt}
  {z : Strand SourcePt} {s : StrandId}

theorem redirect_kept (reach : Reaches c env (Machine.start c) m)
    {src : StepSource} (step : stepAt c env m src = some n) (look : m.strand? s = some z) :
    ∃ Z, n.strand? s = some Z ∧ Z.redirect = z.redirect := by
  rcases FrameReach.record reach step look with same | ⟨X, _, _, _, found, moved⟩
  · exact ⟨z, same, rfl⟩
  · exact ⟨X, found, moved.redirect⟩

/-- Every inherited entry is still present in its owner's strand.
The owner may already have returned when its copy is read at a join. -/
structure CopyOrigins (m : Machine SourcePt) (z : Strand SourcePt) : Prop where
  valid : Redirects z.redirect
  roots : CopyRoots z.id z.redirect
  owner : ∀ e ∈ z.redirect, ∃ y : Strand SourcePt, ∃ i, m.strand? y.id = some y ∧
    e.2 = copyPlace (y.id, 0) i ∧ e ∈ y.redirect

private theorem CopyOrigins.keep (reach : Reaches c env (Machine.start c) m)
    {src : StepSource} (step : stepAt c env m src = some n) (h : CopyOrigins m z) :
    CopyOrigins n z := by
  refine ⟨h.valid, h.roots, ?_⟩
  intro e mem
  obtain ⟨y, i, old, eq, here⟩ := h.owner e mem
  obtain ⟨Y, now, same⟩ := redirect_kept reach step old
  have id := Lineage.foundId now
  exact ⟨Y, i, by rw [id]; exact now, by rw [id]; exact eq, same.symm ▸ here⟩

theorem copy_origins (reach : Reaches c env (Machine.start c) m) :
    ∀ z ∈ m.strands, CopyOrigins m z := by
  refine reaches_invariant (fun m => ∀ z ∈ m.strands, CopyOrigins m z) ?_ ?_ reach
  · intro z hz
    cases List.mem_singleton.mp hz
    exact ⟨⟨by simp, by simp⟩,
      by simp [CopyRoots], by simp [Machine.start]⟩
  intro a n src past ih step z hz
  rcases HeldLive.stepRecords step with ⟨x, X, get, _, _, fol, all⟩ | same
  · have prior := (ih x (List.mem_of_find?_eq_some get)).keep past step
    rcases all z hz with was | rfl | born
    · exact (ih z was).keep past step
    · exact ⟨by rw [fol.same.redirect]; exact prior.valid,
        by rw [fol.same.id, fol.same.redirect]; exact prior.roots,
        by rw [fol.same.redirect]; exact prior.owner⟩
    rcases born.layer with empty | ⟨ids, cells, next, _, shape⟩
    · exact ⟨⟨by simp [empty], by simp [empty]⟩, by simp [CopyRoots, empty], by simp [empty]⟩
    rw [ReplayPlaces.redirectOf, fol.same.redirect] at shape
    have pre := (MemberBeside.ownerOf past get).under
    simp only [Machine.originOf, get] at pre
    rw [← Lineage.foundId get] at pre
    obtain ⟨i, child⟩ := born.child
    have below : x.id <+: z.id := ov_prefix_trans pre ⟨[i], child.symm⟩
    have new : ¬ z.id <+: x.id := by
      intro short
      have small := Lineage.lengthLe short
      have large := Lineage.lengthLe pre
      simp only [child, List.length_append, List.length_cons, List.length_nil] at small
      omega
    obtain ⟨ok, roots⟩ := extendCopies prior.valid prior.roots below new cells
    refine ⟨by rw [shape]; exact ok, by rw [shape]; exact roots, ?_⟩
    intro e he
    rcases born.copies e he with old | ⟨j, eq⟩
    · rw [ReplayPlaces.redirectOf, fol.same.redirect] at old
      exact prior.owner e old
    · exact ⟨z, j, strand?_of_nodup (strandIds_nodup (past.tail step)) hz, eq, he⟩
  · rw [same] at hz
    exact (ih z hz).keep past step

theorem copy_agree (reach : Reaches c env (Machine.start c) m)
    {u v : Strand SourcePt} (hu : u ∈ m.strands) (hv : v ∈ m.strands)
    {a b : CellPlaces × Place} (ha : a ∈ u.redirect) (hb : b ∈ v.redirect)
    (same : a.2.root = b.2.root) : a.1 = b.1 := by
  obtain ⟨x, i, left, l, one⟩ := (copy_origins reach u hu).owner a ha
  obtain ⟨y, j, right, r, two⟩ := (copy_origins reach v hv).owner b hb
  have eq := (copyRootEq (x := x.id) (z := y.id) (i := i) (j := j) (by rwa [← l, ← r])).1
  rw [eq] at left
  cases Option.some.inj (left.symm.trans right)
  exact (copy_origins reach _ (List.mem_of_find?_eq_some left)).valid.unique _ one _ two same

/-- The machine may find any holder's redirect first. All give the
same cell and all copy destinations start at the empty path. -/
theorem stands_for_copy (reach : Reaches c env (Machine.start c) m)
    (hz : z ∈ m.strands) {cl : CellPlaces} {dest : Place} (here : (cl, dest) ∈ z.redirect)
    (path : Path) : m.standsFor ⟨dest.root, path⟩ = cl.above path := by
  have empty : dest.path = [] := ((copy_origins reach z hz).valid.copies _ here).2
  unfold Machine.standsFor
  split
  · rename_i other copy found
    obtain ⟨u, hu, look⟩ := List.exists_of_findSome?_eq_some found
    have mem := List.mem_of_find?_eq_some look
    have covers := List.find?_some look
    change copy.covers ⟨dest.root, path⟩ = true at covers
    have same : dest.root = copy.root := (ov_covers_iff.mp covers).1
    have eq : cl = other := copy_agree reach hz hu here mem same
    have nil : copy.path = [] := ((copy_origins reach u hu).valid.copies _ mem).2
    simp [eq, nil]
  · rename_i miss
    exact (List.find?_eq_none.mp (List.findSome?_eq_none_iff.mp miss z hz) (cl, dest) here
      (by simp [Place.covers, empty])).elim

/-- The first matching redirect keeps exactly the suffix below the cell,
including for an indexed family. -/
theorem stands_for_hit (reach : Reaches c env (Machine.start c) m)
    (hz : z ∈ m.strands) {q : Place} {cl : CellPlaces} {dest : Place}
    (hit : z.redirect.find? (fun e => e.1.covers q) = some (cl, dest)) :
    m.standsFor (q.redirectBy z.redirect) = q := by
  have here := List.mem_of_find?_eq_some hit
  have empty : dest.path = [] := ((copy_origins reach z hz).valid.copies _ here).2
  have covered := List.find?_some hit
  change (cl.below q).isSome = true at covered
  obtain ⟨path, suffix⟩ := Option.isSome_iff_exists.mp covered
  unfold Place.redirectBy
  rw [hit]
  simp only [empty, List.nil_append, suffix, Option.getD_some]
  exact (stands_for_copy reach hz here path).trans (CellPlaces.above_below suffix)

end Kernel.CallProof
