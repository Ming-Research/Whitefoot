module

public import Whitefoot.CallProof.MemberLayer
public import Whitefoot.CallProof.CopyOrigins

/-! # Locating a write through a member's inherited redirects [WAIT-2]

The source statement constrains the original place. The edit at the
numbered copy uses the actor's first matching redirect, which need not
be the first entry of the owner's layer. -/

@[expose] public section


namespace Kernel.SourceCopyWrites

open CallProof JoinProtection

variable {c : Started SiteCode} {env : Env} {b : MemberSite SourcePt} {k : MemberKey}
  {z : StrandId} {end_ m n : Machine SourcePt} {x : CellPart}

private theorem kept {u : Machine SourcePt} {entry : CellPlaces × Place}
    (reach : Reaches c env (Machine.start c) u) (path : Reaches c env u m)
    (here : ∃ w, u.strand? z = some w ∧ entry ∈ w.redirect) :
    ∃ w, m.strand? z = some w ∧ entry ∈ w.redirect := by
  induction path with
  | refl => exact here
  | step _ _ _ src step _ ih =>
    obtain ⟨w, look, mem⟩ := here
    obtain ⟨v, found, eq⟩ := redirect_kept reach step look
    exact ih (reach.tail (s := src) step) ⟨v, found, by rwa [eq]⟩

theorem layerAt (occ : b.Occurs c env end_) (starts : b.Starts z k)
    (path : Reaches c env b.start m) {i : Nat} {cl : Cell} (at_ : b.cells[i]? = some cl) :
    ∃ w, m.strand? z = some w ∧ (cl.places, copyPlace (z, 0) i) ∈ w.redirect := by
  have step := occ.2.2.2.2.2.2.2.1
  apply kept (occ.1.tail (s := .strand b.starter.id) step) path
  have absent := Birth.bornAbsent (src := .strand b.starter.id) occ.1 step starts.2.2.2.2.2.2
    starts.2.2.2.2.2.1 starts.2.2.1
  obtain ⟨w, found, _⟩ := Birth.bornFrame (src := .strand b.starter.id) occ.1 step
    starts.2.2.2.2.2.2 starts.2.2.2.2.2.1 starts.2.2.1
  refine ⟨w, found, ?_⟩
  have id := Lineage.foundId found
  have mem := List.mem_of_find?_eq_some found
  have fresh : w ∉ b.before.strands := fun h =>
    List.find?_eq_none.mp absent w h (by simp [id])
  obtain ⟨base, _, _, _, old, _, data⟩ := launchStep occ
  rw [data.2.2.1] at mem
  rcases JoinWrites.setMem mem with eq | born
  · have own : z = b.starter.id := id.symm.trans ((congrArg Strand.id eq).trans rfl)
    rw [own, occ.2.1] at absent
    cases absent
  obtain ⟨_, _, _, _, _, _, _, _, _, _, shape, _⟩ :=
    (HeldLive.launch_born b.starter.id b.frame.origin (b.before.counts b.frame.origin).sites
      b.cells b.starter.reach b.entries base 0 w born).resolve_left (fun h => fresh (old ▸ h))
  rw [shape, id]
  apply List.mem_append_left
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp at_
  exact (inLayer (z := z) (cells := b.cells)).mpr ⟨i, hi, rfl⟩

/-- Invert overlap at the copy before classifying the source write.
A direct child-copy read during a join cannot be this event. -/
theorem original (occ : b.Occurs c env end_) (starts : b.Starts z k)
    (path : Reaches c env b.start m) (part : x.In b.cells)
    {a : Access} {s : StrandId} (origin : CopyOrigin m z s a) (write : a.writes = true)
    (hit : a.place.overlaps (x.copy (z, 0)) = true) :
    x.cell.covers (m.standsFor a.place) = true ∧
      (m.standsFor a.place = x.cell → a.place = x.copy (z, 0)) := by
  obtain ⟨cl, at_, _, _, member⟩ := part
  obtain ⟨w, found, here⟩ := layerAt occ starts path at_
  obtain ⟨actor, look, redirected | direct⟩ := origin
  · obtain ⟨q, places, dest, _, actual, first, root, source⟩ := redirected
    have reach := (occ.1.tail (s := .strand b.starter.id) occ.2.2.2.2.2.2.2.1).trans path
    have actorMem := List.mem_of_find?_eq_some look
    have entry := List.mem_of_find?_eq_some first
    have empty : dest.path = [] := ((copy_origins reach actor actorMem).valid.copies _ entry).2
    have same : a.place.root = (x.copy (z, 0)).root := by
      simp only [Place.overlaps, Bool.or_eq_true] at hit
      rcases hit with left | right
      · exact (ov_covers_iff.mp left).1.symm
      · exact (ov_covers_iff.mp right).1
    have agree : places = cl.places := copy_agree reach actorMem (List.mem_of_find?_eq_some found)
      entry here (root.symm.trans same)
    have covered := List.find?_some first
    change (places.below q).isSome = true at covered
    obtain ⟨l, below⟩ := Option.isSome_iff_exists.mp covered
    have suffix : a.place.path = l := by
      rw [actual, Place.redirectBy, first]
      simp [empty, below]
    rw [agree] at below
    have self : cl.places.below x.cell = some x.sub := by
      simpa using CellPlaces.below_part member (p := x.cell) (by simp [Place.covers])
    rw [source]
    constructor
    · simp only [Place.overlaps, Bool.or_eq_true] at hit
      rcases hit with left | right
      · obtain ⟨p, sub, other, cover, eq⟩ := (cl.places.below_iff q l).mp below
        have pre : l <+: x.sub := suffix ▸ (ov_covers_iff.mp left).2
        rw [eq] at pre
        obtain ⟨rfl, _⟩ := other.same member (l := q.path.drop p.path.length) (l' := []) (by simpa using pre)
        exact cover
      · exact CellPlaces.below_covers self below (by rw [← suffix]; exact (ov_covers_iff.mp right).2)
    · intro eq
      rw [eq, self] at below
      have paths : a.place.path = (x.copy (z, 0)).path := suffix.trans (Option.some.inj below).symm
      exact (congrArg (fun r => Place.mk r a.place.path) same).trans
        (congrArg (Place.mk (x.copy (z, 0)).root) paths)
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, eq, _⟩ := direct
    rw [eq] at write
    cases write

/-- The write condition of indexedCopy, with the source condition stated
only at the original part. -/
theorem writes (occ : b.Occurs c env end_) (starts : b.Starts z k)
    (path : Reaches c env b.start m) (part : x.In b.cells)
    (origins : ∀ e ∈ stepEvents m n, ∀ a, e.kind = .access a → a.writes = true →
      a.place.root = (x.copy (z, 0)).root → CopyOrigin m z e.strand a)
    (source : ∀ e ∈ stepEvents m n, ∀ a, e.kind = .access a → a.writes = true →
      CopyOrigin m z e.strand a → x.cell.covers (m.standsFor a.place) = true →
      m.standsFor a.place = x.cell ∧ a.kind ≠ .consume) :
    ∀ e ∈ stepEvents m n, ∀ a, e.kind = .access a → a.writes = true →
      a.place.overlaps (x.copy (z, 0)) = true →
      a.place = x.copy (z, 0) ∧ a.kind ≠ .consume := by
  intro e mem a kind write hit
  have root : a.place.root = (x.copy (z, 0)).root := by
    simp only [Place.overlaps, Bool.or_eq_true] at hit
    rcases hit with left | right
    · exact (ov_covers_iff.mp left).1.symm
    · exact (ov_covers_iff.mp right).1
  have from_ := origins e mem a kind write root
  obtain ⟨under, recover⟩ := original occ starts path part from_ write hit
  obtain ⟨same, keep⟩ := source e mem a kind write from_ under
  exact ⟨recover same, keep⟩

/-- At a particular turn after the launch, use the event's trace index to
obtain the actual actor and the first matching redirect. -/
theorem writesAt {Q T : Type} [DecidableEq T] {J : Judges Q} {view : LaunchReading SourcePt Q T}
    {ms : Nat → Machine SourcePt} {p j t : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
    {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
    (endpoint : MemberEndpoint c env J view (ms p)) (run : RunTo c env ms p)
    (launch : MemberLaunch c env ms p j st g members cells next z k)
    (after : j < t) (lt : t < p) (part : x.In cells)
    (actors : ∀ e ∈ stepEvents (ms t) (ms (t+1)), ∀ a, e.kind = .access a → a.writes = true →
      a.place.root = (x.copy (z, 0)).root → z <+: e.strand)
    (source : ∀ e ∈ stepEvents (ms t) (ms (t+1)), ∀ a, e.kind = .access a → a.writes = true →
      CopyOrigin (ms t) z e.strand a → x.cell.covers ((ms t).standsFor a.place) = true →
      (ms t).standsFor a.place = x.cell ∧ a.kind ≠ .consume) :
    ∀ e ∈ stepEvents (ms t) (ms (t+1)), ∀ a, e.kind = .access a → a.writes = true →
      a.place.overlaps (x.copy (z, 0)) = true →
      a.place = x.copy (z, 0) ∧ a.kind ≠ .consume := by
  obtain ⟨site, occ, starts, first, _, _, listed⟩ := launch.occurs run after (Nat.le_of_lt lt)
  have path : Reaches c env site.start (ms t) := by
    rw [first]
    exact run.reaches after (Nat.le_of_lt lt)
  refine writes occ starts path (by rwa [listed]) ?_ source
  intro e mem a kind write root
  obtain ⟨i, seen⟩ := List.getElem?_of_mem mem
  rw [stepEvents, List.getElem?_drop, Array.getElem?_toList] at seen
  have turn : AtTurn ms t ((ms t).trace.size + i) e := ⟨Nat.le_add_right _ _, seen⟩
  obtain ⟨_, _, _, made, _⟩ := turn.made run lt kind
  exact endpoint.copy_origin run launch after lt (actors e mem a kind write root) made
    ⟨(z, 0), x.index, root⟩

#print axioms writesAt

end Kernel.SourceCopyWrites
