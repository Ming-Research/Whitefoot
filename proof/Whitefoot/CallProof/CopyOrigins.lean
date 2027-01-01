module

public import Whitefoot.StatementCover
public import Whitefoot.PhysicalReading
public import Whitefoot.CallProof.AccessCauses
public import Whitefoot.ConcurrencyProof.SerialJoins

/-! # A copy's numbered entry survives the end of its activation [WAIT-2] -/

@[expose] public section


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

theorem CopyOrigins.keep (reach : Reaches c env (Machine.start c) m)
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

/-- A member record retains its initial layer until the join. In
particular this needs no live frame for activation zero. -/
def JoiningLayers (m : Machine SourcePt) : Prop :=
  ∀ s x, m.strand? s = some x → ∀ ids cells next, x.mode = .joining ids cells next →
    ∀ z ∈ ids, ∀ (i : Nat) cl, cells[i]? = some cl →
      ∃ w, m.strand? z = some w ∧ (cl.places, copyPlace (z, 0) i) ∈ w.redirect

/-- Each child a join waits for redirects each cell to its own copy. -/
theorem joining_layers (reach : Reaches c env (Machine.start c) m) : JoiningLayers m := by
  refine reaches_invariant JoiningLayers ?_ ?_ reach
  · intro s x look ids cells next mode
    rw [(SerialJoins.start_strand look).1] at mode
    cases mode
  intro a b src past ih step s x look ids cells next mode z child i cl at_
  have kept (y : Strand SourcePt) (old : a.strand? s = some y)
      (before : y.mode = .joining ids cells next) :
      ∃ w, b.strand? z = some w ∧ (cl.places, copyPlace (z, 0) i) ∈ w.redirect := by
    obtain ⟨w, found, here⟩ := ih s y old ids cells next before z child i cl at_
    obtain ⟨W, now, same⟩ := redirect_kept past step found
    exact ⟨W, now, by rw [same]; exact here⟩
  rcases SerialJoins.records past step look with
    same | ⟨y, rfl, old, _, entered⟩ | ⟨_, _, _, never⟩ | ⟨run, _⟩
  · exact kept x same mode
  · rcases entered ids cells next mode with ⟨_, eq⟩ |
      ⟨run, idle, _, _, f, fs, store, evs, ctl, frames, row, how⟩
    · exact kept y old (eq.symm.trans mode)
    rcases how with ⟨rfl, _⟩ | ⟨entries, rfl, chosen, _, _, _, children⟩
    · simp at at_
    obtain ⟨absent, w, found, _⟩ := children z child
    have sid := Lineage.foundId old
    let site : MemberSite SourcePt := ⟨a, y, f, entries, cells, next, store, b⟩
    have occ : site.Occurs c env b :=
      ⟨past, Lineage.lookupSelf old, run, idle, ⟨fs, frames⟩, ⟨evs, row⟩, chosen,
        by change stepBy c env a y.id = some b; rw [sid]; exact step, .refl _⟩
    obtain ⟨base, _, _, _, prior, _, data⟩ := launchStep occ
    have mem : w ∈ site.start.strands := List.mem_of_find?_eq_some found
    have fresh : w ∉ a.strands := by
      intro was
      have get := strand?_of_nodup (strandIds_nodup past) was
      rw [Lineage.foundId found, absent] at get
      cases get
    refine ⟨w, found, ?_⟩
    rw [data.2.2.1] at mem
    rcases JoinWrites.setMem mem with rfl | born
    · have id := Lineage.foundId found
      change y.id = z at id
      rw [← id, sid, old] at absent
      cases absent
    obtain ⟨_, _, _, _, _, _, _, _, _, _, shape, _⟩ :=
      (HeldLive.launch_born site.starter.id site.frame.origin
        (site.before.counts site.frame.origin).sites site.cells site.starter.reach site.entries
        base 0 w born).resolve_left (fun h => fresh (prior ▸ h))
    rw [shape, Lineage.foundId found]
    apply List.mem_append_left
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp at_
    exact (inLayer (z := z) (cells := cells)).mpr ⟨i, hi, rfl⟩
  · exact (never ids cells next mode).elim
  · cases run.symm.trans mode

/-- The physical read identifies the child and the cell at its index.
A family scan stands for the base, a part for the selected element. -/
theorem JoinedCopy.original (reach : Reaches c env (Machine.start c) m)
    (look : m.strand? s = some z) {ids : List StrandId} {cells : List Cell} {next : SourcePt}
    (mode : z.mode = .joining ids cells next) {act : ActId} {i : Nat} {l : Path}
    (child : act ∈ ids.map fun y => (y, 0))
    (source : JoinedCopy m.store (ids.map fun y => (y, 0)) cells i l) :
    ∃ y ∈ ids, act = (y, 0) ∧ ∃ cl, cells[i]? = some cl ∧
      m.standsFor ⟨(copyPlace act i).root, l⟩ = cl.places.above l ∧
      ((l = [] ∧ cl.elements.isSome = true ∧ cl.places.above l = cl.cell) ∨
        ∃ part ∈ joinedParts m.store (ids.map fun w => (w, 0)) 0 cells,
          part.index = i ∧ part.sub = l ∧ cl.places.above l = part.cell) := by
  obtain ⟨y, mem, rfl⟩ := List.mem_map.mp child
  refine ⟨y, mem, rfl, ?_⟩
  have recover (j : Nat) (cl : Cell) (at_ : cells[j]? = some cl) (path : Path) :
      m.standsFor ⟨(copyPlace (y, 0) j).root, path⟩ = cl.places.above path := by
    obtain ⟨w, found, entry⟩ := joining_layers reach s z look ids cells next mode y mem j cl at_
    exact stands_for_copy reach (List.mem_of_find?_eq_some found) entry path
  cases source with
  | part part here =>
    obtain ⟨cl, at_, _, _, sel⟩ := joinedParts_in here
    exact ⟨cl, at_, recover _ _ at_ _, .inr ⟨part, here, rfl, rfl, by
      simpa using sel.above []⟩⟩
  | family j cl at_ many =>
    obtain ⟨e, eq⟩ := Option.isSome_iff_exists.mp many
    exact ⟨cl, at_, recover _ _ at_ _, .inl ⟨rfl, many, by
      simp [Cell.places, CellPlaces.above, eq]⟩⟩

end Kernel.CallProof
