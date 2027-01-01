module

public import Whitefoot.DescribeProof.MemberHomes

/-!
# The name of a released place

A frame names its own bindings through its home map. A history can also
mention older owners. Every link of that history stays within the same
reaching activation, so a release at the current home has one source name.
-/

@[expose] public section


namespace Kernel.DescribeProof.MemberStacks

variable {c : SiteCode} {m : Machine SourcePt}

theorem Located.historyFamily (h : Located c m) {x : ActId × MemberAt} (hx : x ∈ m.historyMembers)
    (n : String) :
    Family m x.2.base x.1 ∧ Family m x.2.base (x.2.owner x.1 n) ∧ Family m x.2.base (x.2.home x.1 n) := by
  obtain ⟨s, hs, mem⟩ := List.mem_flatMap.mp hx
  obtain ⟨f, hf, pair⟩ := List.mem_filterMap.mp mem
  obtain ⟨w, inside, rfl⟩ := Option.map_eq_some_iff.mp pair
  have self : Family m w.base f.act := ⟨s, hs, f, hf, rfl, by rw [inside]; rfl⟩
  have names := (locations (h.stack s hs) hf).2 n
  rw [inside] at names
  refine ⟨self, ?_, ⟨s, hs, names.base⟩⟩
  obtain ⟨g, hg, _, p⟩ := h.parent hs hf inside
  obtain ⟨ns, outer⟩ := p.outer
  change Family m w.base (w.owner f.act n)
  unfold MemberAt.owner
  rw [outer]
  cases look : (outerNames g.point.inside g.act ns).lookup n with
  | none => exact self
  | some a =>
    have eq := MemberInputs.inherited (inside := g.point.inside) (act := g.act) (ns := ns) (n := n) look
    change Family m w.base a
    rw [eq, p.base]
    exact ⟨s, hs, ((locations (h.stack s hs) hg).2 n).base⟩

private theorem links (h : Located c m) {a b : ActId} (family : Family m b a) (n : String)
    {x : ActId × MemberAt} (hx : x ∈ m.historyMembers) :
    x.2.asBase x.1 (.binding a n) = .binding b n ∨
      (x.2.asBase x.1 (.binding a n) = .binding a n ∧ a ≠ x.1) := by
  obtain ⟨self, owner, home⟩ := h.historyFamily hx n
  simp only [MemberAt.asBase]
  split
  · rename_i eq
    left
    have same : Family m x.2.base a := by
      rcases eq with rfl | rfl | rfl
      · exact self
      · exact owner
      · exact home
    rw [h.unique same family]
  · rename_i ne
    exact .inr ⟨rfl, fun eq => ne (.inl eq)⟩

theorem Located.history (h : Located c m) {a b : ActId} (family : Family m b a) (n : String) :
    historyNames m.historyMembers (.binding a n) = .binding b n := by
  have target : a = b ∨ ∃ x ∈ m.historyMembers, a = x.1 := by
    obtain ⟨s, hs, f, hf, rfl, eq⟩ := family
    cases inside : f.point.inside with
    | none => rw [inside] at eq; exact .inl eq
    | some w =>
      exact .inr ⟨(f.act, w), List.mem_flatMap.mpr ⟨s, hs, List.mem_filterMap.mpr
        ⟨f, hf, by simp [inside]⟩⟩, rfl⟩
  have base : Family m b b := by
    obtain ⟨s, hs, f, hf, _, rfl⟩ := family
    exact ⟨s, hs, (locations (h.stack s hs) hf).1⟩
  suffices ∀ xs : Members, xs ⊆ m.historyMembers → ∀ d, Family m b d →
      (d = b ∨ ∃ x ∈ xs, d = x.1) → historyNames xs (.binding d n) = .binding b n from
    this _ (fun _ hx => hx) a family target
  intro xs
  induction xs with
  | nil =>
    intro d _ _ hit
    simp at hit
    exact congrArg (fun i => Root.binding i n) hit
  | cons x xs ih =>
    intro sub d fam hit
    have next := ih (fun _ hx => sub (List.mem_cons_of_mem _ hx))
    change historyNames xs (x.2.asBase x.1 (.binding d n)) = _
    rcases links h fam n (sub List.mem_cons_self) with eq | ⟨eq, ne⟩
    · rw [eq]
      exact next b base (.inl rfl)
    · rw [eq]
      apply next d fam
      rcases hit with same | ⟨y, hy, same⟩
      · exact .inl same
      rcases List.mem_cons.mp hy with rfl | tail
      · exact absurd same ne
      · exact .inr ⟨y, tail, same⟩

theorem Located.agree (h : Located c m) {s : Strand SourcePt} (hs : s ∈ m.strands)
    {f : Frame SourcePt} {fs : Frames} (head : s.frames = f :: fs) (n : String) :
    let a := homeIn f.point.inside f.act n
    historyNames m.historyMembers (.binding a n) = viewNames m.running (.binding a n) := by
  have names := (locations (h.stack s hs) (f := f) (by rw [head]; exact List.mem_cons_self)).2 n
  have eq := h.history (a := homeIn f.point.inside f.act n) (b := reaching f.point.inside f.act)
    ⟨s, hs, names.base⟩ n
  dsimp only
  rw [eq]
  cases inside : f.point.inside with
  | none => exact (h.fixed hs head inside n).symm
  | some w =>
    obtain ⟨xs, ys, running, apart⟩ := h.running hs head inside
    have place := MemberSelections.home running apart n
    simp only [MemberAt.place, Place.binding, ↓reduceIte] at place
    exact (congrArg Place.root place).symm

theorem Located.release (h : Located c m) {s : Strand SourcePt} (hs : s ∈ m.strands)
    {f : Frame SourcePt} {fs : Frames} (head : s.frames = f :: fs) (walk : Owned → List ObjId)
    {p : Place} {n : String} (slot : p.root = .binding (homeIn f.point.inside f.act n) n) :
    Kernel.release walk m.asSource s.id (p.renamed (viewNames m.running)) =
      (Kernel.release walk m s.id p).map fun x =>
        (x.1.named (viewNames m.running) (m.readEvent m.historyMembers), x.2) := by
  apply release_asSource
  rw [slot]
  exact h.agree hs head n

def localRoot (a : ActId) : Root → Root
  | .binding _ n => .binding a n
  | _ => .binding a ""

open RowsAlong in
/-- Both lists supplied by the reader consist of places rooted in the
current activation. Rename everything else into that activation and use
the reader law at the same activation on both sides. -/
theorem releaseRoot {prm : RowParams} (rd : ReaderFollows prm) {pt : SourcePt} {a : ActId}
    {gone : List String} {rel : List (Place × (Owned → List ObjId))}
    (origin : prm.release pt a gone = rel ∨ prm.remaining pt a gone = some rel)
    {e : Place × (Owned → List ObjId)} (mem : e ∈ rel) :
    ∃ n, e.1.root = .binding a n := by
  have fixes : ∀ n, localRoot a (.binding a n) = .binding a n := fun _ => rfl
  have eq : rel = releasesRenamed (localRoot a) rel := by
    rcases origin with rfl | rest
    · exact rd.release fixes pt gone
    · have mapped := rd.remaining fixes pt gone
      rw [rest] at mapped
      exact Option.some.inj mapped
  rw [eq] at mem
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp mem
  change ∃ n, localRoot a d.1.root = .binding a n
  cases d.1.root <;> exact ⟨_, rfl⟩

open RowsAlong in
/-- So do the temporaries of the fields a pattern leaves to `..`. -/
theorem coveredRoot {prm : RowParams} (rd : ReaderFollows prm) {pt : SourcePt} {a : ActId} {p : TakenParts}
    (given : prm.parts pt a = some p) {e : Place × (Owned → List ObjId)} (mem : e ∈ p.covered.map (·.2)) :
    ∃ n, e.1.root = .binding a n := by
  have fixes : ∀ n, localRoot a (.binding a n) = .binding a n := fun _ => rfl
  have mapped := rd.parts fixes pt
  rw [given] at mapped
  have eq : p = p.renamed (localRoot a) := Option.some.inj mapped
  rw [eq] at mem
  obtain ⟨c, covered, rfl⟩ := List.mem_map.mp mem
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp covered
  change ∃ n, localRoot a d.2.1.root = .binding a n
  cases d.2.1.root <;> exact ⟨_, rfl⟩

theorem Located.memberRelease (h : Located c m) {s : Strand SourcePt} (hs : s ∈ m.strands)
    {f : Frame SourcePt} {fs : Frames} (head : s.frames = f :: fs)
    {w : MemberAt} (inside : f.point.inside = some w)
    {ends : List String} {rel : List (Place × (Owned → List ObjId))}
    (localPlaces : ∀ e ∈ rel, ∃ n, e.1.root = .binding f.act n)
    {e : Place × (Owned → List ObjId)} (mem : e ∈ w.releases f.act ends rel) :
    Kernel.release e.2 m.asSource s.id (e.1.renamed (viewNames m.running)) =
      (Kernel.release e.2 m s.id e.1).map fun x =>
        (x.1.named (viewNames m.running) (m.readEvent m.historyMembers), x.2) := by
  obtain ⟨d, kept, rfl⟩ := List.mem_map.mp mem
  obtain ⟨n, slot⟩ := localPlaces d (List.mem_filter.mp kept).1
  apply h.release hs head _ (n := n)
  simp [MemberAt.place, slot, inside, homeIn]

#print axioms releaseRoot
#print axioms coveredRoot
#print axioms Located.memberRelease
#print axioms Located.history
#print axioms Located.release

end Kernel.DescribeProof.MemberStacks
