module

public import Whitefoot.DescribeProof.MemberRunLower

/-!
# Stack order under the current reading

The frames of a group down to its starter read the same activation.
Consequently the exchanges in a strand preserve the cut strictly
below the reading activation, in both directions.
-/

@[expose] public section


namespace Kernel.DescribeProof.MemberStacks

variable {c : SiteCode}

private theorem nextReads {fn : String} {p : SPos} {base : ActId} {f : Frame SourcePt}
    (follows : AfterMember c fn p base f) : f.readAct = base := by
  cases follows with
  | next _ _ _ _ _ _ _ _ of _ => exact readAct_of_some of
  | leave _ _ _ _ _ _ _ _ _ reads _ => exact reads
  | iterate _ _ _ _ _ _ _ _ _ of _ => exact readAct_of_some of
  | finish _ _ _ _ _ reads _ => exact reads

variable {m : Machine SourcePt} {x : Strand SourcePt} {pre post : Frames} {base a d : ActId}

/-- Cut just below the frame that reached the site. Call members also
read that activation, but have no exchange of their own. -/
structure Cut (x : Strand SourcePt) (base : ActId) (pre post : Frames) : Prop where
  split : x.frames = pre ++ post
  last : ∃ front, pre.map Frame.act = front ++ [base]
  reads : ∀ f ∈ pre, f.readAct = base

private theorem cutFrames {fs : Frames} {g : Frame SourcePt} (stack : Stacked (Linked c) (g :: fs)) :
    ∃ before after, g :: fs = before ++ after ∧ (∃ front, before.map Frame.act = front ++ [g.readAct]) ∧
      ∀ f ∈ before, f.readAct = g.readAct := by
  have bare : ∀ (g : Frame SourcePt) (fs : Frames), g.point.memberOf = none → ∃ before after, g :: fs = before ++ after ∧
      (∃ front, before.map Frame.act = front ++ [g.readAct]) ∧ ∀ f ∈ before, f.readAct = g.readAct := by
    intro g fs role
    refine ⟨[g], fs, rfl, ⟨[], ?_⟩, ?_⟩
    · rw [readAct_of_none (f := g) role]
      rfl
    · intro f hf
      cases List.mem_singleton.mp hf
      rfl
  induction fs generalizing g with
  | nil =>
    apply bare
    cases role : g.point.memberOf with
    | none => rfl
    | some data =>
      obtain ⟨fn, p, act⟩ := data
      obtain ⟨_, _, eq, _⟩ := stack.1 fn p act role
      cases eq
  | cons f rest ih =>
    cases role : g.point.memberOf with
    | none => exact bare g _ role
    | some data =>
      obtain ⟨fn, p, act⟩ := data
      obtain ⟨k, tail, eq, follows⟩ := stack.1 fn p act role
      cases eq
      have same := (readAct_of_some (f := g) role).trans (nextReads follows).symm
      obtain ⟨before, after, eq, ⟨front, last⟩, reads⟩ := ih stack.2
      refine ⟨g :: before, after, congrArg (List.cons g) eq,
        ⟨g.act :: front, by rw [List.map_cons, last, same, List.cons_append]⟩, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | tail
      · rfl
      exact (reads z tail).trans same.symm

theorem Located.cut (h : Located c m) (hx : x ∈ m.strands) {g : Frame SourcePt} {fs : Frames}
    (head : x.frames = g :: fs) : ∃ before after, Cut x g.readAct before after := by
  have stack := Tracked.links (h.stack x hx)
  rw [head] at stack
  obtain ⟨before, after, eq, has, reads⟩ := cutFrames stack
  exact ⟨before, after, head.trans eq, has, reads⟩

theorem Cut.has (cut : Cut x base pre post) : base ∈ pre.map Frame.act := by
  obtain ⟨front, last⟩ := cut.last
  rw [last]
  exact List.mem_append_right _ List.mem_cons_self

theorem Cut.older {b : Started SiteCode} {env : Env} {z : Machine SourcePt}
    (cut : Cut x base pre post) (hx : x ∈ m.strands)
    (reach : Reaches b env (Machine.start b) z) (path : Reaches b env z m)
    (old : FrameStep.Allocated z a) (fresh : ¬ FrameStep.Allocated z base)
    (frame : a ∈ x.frames.map Frame.act) : a ∈ post.map Frame.act := by
  obtain ⟨front, last⟩ := cut.last
  rw [cut.split, List.map_append, last] at frame
  rcases List.mem_append.mp frame with upper | lower
  · rcases List.mem_append.mp upper with above | same
    · obtain ⟨before, after, split⟩ := List.append_of_mem above
      exfalso
      apply olderNotAbove reach path old fresh
      refine ⟨x, hx, after ++ [base] ++ post.map Frame.act, ⟨before, ?_⟩, ?_⟩
      · rw [stackActs, FrameReach.keys, List.map_map]
        change _ = x.frames.map Frame.act
        rw [cut.split, List.map_append, last, split]
        simp only [List.append_assoc, List.cons_append]
      · exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
    · have eq := List.mem_singleton.mp same
      exact (fresh (eq ▸ old)).elim
  exact lower

/-- An entry record and a current member read the same activation.
Its earlier callers are exactly the frames below the current cut. -/
theorem Cut.entry {b : Started SiteCode} {env : Env} {z : Machine SourcePt}
    {f : Frame SourcePt} {y : Strand SourcePt} {fs : Frames}
    (cut : Cut x base pre post) (hx : x ∈ m.strands)
    (reach : Reaches b env (Machine.start b) z) (path : Reaches b env z m)
    (hy : y ∈ z.strands) (id : y.id = x.id) (head : y.frames = f :: fs)
    (act : f.act = base) : post.map Frame.act = fs.map Frame.act := by
  obtain ⟨front, last⟩ := cut.last
  have sub : base :: post.map Frame.act <:+ stackActs x := by
    refine ⟨front, ?_⟩
    rw [stackActs, FrameReach.keys, List.map_map]
    change _ = x.frames.map Frame.act
    rw [cut.split, List.map_append, last, List.append_assoc, List.cons_append, List.nil_append]
  have inv := FrameReach.struct_reaches reach
  have old := inv.allocated hy (owned_frame (f := f) (by rw [head]; exact List.mem_cons_self))
  rw [act] at old
  obtain ⟨w, hw, same, prior⟩ := stackEarlier reach path old hx sub
  have eq := SerialSites.nodup_inj inv.nd w hw y hy (same.trans id.symm)
  subst w
  have nd : (stackActs y).Nodup := (List.nodup_append.mp (inv.once y hy)).1
  have shape : stackActs y = base :: fs.map Frame.act := by
    rw [stackActs, FrameReach.keys, List.map_map]
    change y.frames.map Frame.act = _
    rw [head, List.map_cons, act]
  rw [shape] at prior nd
  rcases List.suffix_cons_iff.mp prior with all | shorter
  · exact (List.cons.inj all).2
  exact False.elim ((List.nodup_cons.mp nd).1 (shorter.subset List.mem_cons_self))

theorem Cut.disjoint (cut : Cut x base pre post) (h : Located c m) (hx : x ∈ m.strands)
    (upper : d ∈ pre.map Frame.act) (lower : d ∈ post.map Frame.act) : False := by
  have nd := (List.nodup_append.mp (h.inv.once x hx)).1
  rw [FrameReach.keys, List.map_map, cut.split, List.map_append] at nd
  exact (List.nodup_append.mp nd).2.2 _ upper _ lower rfl

theorem Cut.family (cut : Cut x base pre post) (h : Located c m) (hx : x ∈ m.strands)
    {b : ActId} (lower : a ∈ post.map Frame.act) (family : Family m b a) :
    b ∈ post.map Frame.act := by
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp lower
  have sub : post <:+ x.frames := ⟨pre, cut.split.symm⟩
  have own : Family m (reaching f.point.inside f.act) f.act :=
    ⟨x, hx, f, sub.subset hf, rfl, rfl⟩
  obtain ⟨k, hk, act, _⟩ := (locations ((h.stack x hx).suffix sub) hf).1
  exact List.mem_map.mpr ⟨k, hk, act.trans (h.unique own family)⟩

theorem Cut.upper (cut : Cut x base pre post) (h : Located c m) (hx : x ∈ m.strands)
    {b : ActId} (family : Family m b d) (atBase : b ∈ (x.frames.map Frame.act)) :
    d ∈ pre.map Frame.act ∨ d ∈ post.map Frame.act := by
  obtain ⟨y, hy, f, hf, rfl, rfl⟩ := family
  obtain ⟨g, hg, eq⟩ := List.mem_map.mp atBase
  obtain ⟨k, hk, act, _⟩ := (locations (h.stack y hy) hf).1
  have id := (h.inv.apart y hy x hx _ (owned_frame hk)).1 _ (owned_frame hg)
    (congrArg Prod.fst (act.trans eq.symm))
  have same := SerialSites.nodup_inj h.inv.nd y hy x hx id
  subst y
  rw [cut.split] at hf
  exact (List.mem_append.mp hf).imp (fun mem => List.mem_map_of_mem mem) (fun mem => List.mem_map_of_mem mem)

theorem Cut.preimage (cut : Cut x base pre post) (h : Located c m) (hx : x ∈ m.strands)
    {n : String} (lower : a ∈ post.map Frame.act)
    (mapped : viewNames m.running (.binding d n) = .binding a n) : d ∈ post.map Frame.act := by
  by_cases has : ∃ b, Family m b d
  · obtain ⟨b, family⟩ := has
    have low := cut.family h hx lower (h.mapsFamily family mapped)
    refine (cut.upper h hx family (by rw [cut.split, List.map_append]; exact List.mem_append_right _ low)).resolve_left ?_
    intro top
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp top
    have own : Family m (reaching f.point.inside f.act) f.act := by
      refine ⟨x, hx, f, ?_, rfl, rfl⟩
      rw [cut.split]
      exact List.mem_append_left _ hf
    rw [← h.unique own family] at low
    cases inside : f.point.inside with
    | none =>
      rw [inside] at low
      exact cut.disjoint h hx (List.mem_map_of_mem hf) low
    | some w =>
      have member : f.point.memberOf = some (w.fn, w.region, w.base) := by
        cases role : f.point.caller with
        | none => simp [SourcePt.inside, role] at inside
        | some caller =>
          cases caller <;> simp [SourcePt.inside, role] at inside <;>
            simp [SourcePt.memberOf, SourcePt.callAct?, SourcePt.inside, role, inside]
      rw [inside] at low
      have eq := (readAct_of_some (f := f) member).symm.trans (cut.reads f hf)
      exact cut.disjoint h hx cut.has (eq ▸ (show w.base ∈ post.map Frame.act from low))
  have fixed := h.unframed (fun b mem => has ⟨b, mem⟩) n
  rw [(Root.binding.inj (fixed.symm.trans mapped)).1]
  exact lower

theorem Cut.below (cut : Cut x base pre post) (h : Located c m) (hx : x ∈ m.strands)
    (lower : a ∈ post.map Frame.act) (family : Family m base d) : LowerOnStack m a d := by
  have upper := (cut.upper h hx family (by
    rw [cut.split, List.map_append]
    exact List.mem_append_left _ cut.has)).resolve_right
    (fun low => cut.disjoint h hx cut.has (cut.family h hx low family))
  obtain ⟨before, after, split⟩ := List.append_of_mem upper
  refine ⟨x, hx, after ++ post.map Frame.act, ⟨before, ?_⟩, List.mem_append_right _ lower⟩
  rw [stackActs, FrameReach.keys, List.map_map]
  change _ = x.frames.map Frame.act
  rw [cut.split, List.map_append, split, List.append_assoc, List.cons_append]

theorem InScope.lower {b : Started SiteCode} {env : Env} {g : Frame SourcePt}
    (h : Located b.code m) (reach : Reaches b env (Machine.start b) m)
    (rows : RowsStayLocalIn b env m) (hx : x ∈ m.strands)
    (cut : Cut x (reaching g.point.inside g.act) pre post) (lower : a ∈ post.map Frame.act)
    (fn : SourceFn) (p : SPos) (pi : PosInfo) (n : String) : InScope m g fn p pi a n := by
  refine .inr ⟨fun family => cut.disjoint h hx cut.has (cut.family h hx lower family), ?_⟩
  intro q eq v get d name mem family
  obtain ⟨z, rfl⟩ := preimageBinding _ eq
  have below := cut.below h hx (cut.preimage h hx lower eq) family
  obtain ⟨t, ht, root⟩ := MemberInputs.namedPlace mem
  exact noUp reach rows z d below n v get t ht name root

theorem InScope.fromEntry {b : Started SiteCode} {env : Env} {z : Machine SourcePt}
    {s : StrandId} {f g : Frame SourcePt}
    (h : Located b.code m) (reach : Reaches b env (Machine.start b) z)
    (path : Reaches b env z m) (rows : RowsStayLocalIn b env m)
    (ready : Ready m s g) (atEntry : Ready z s f)
    (same : f.act = g.readAct) (ordinary : g.point.callAct? = none)
    (caller : ∀ y, z.strand? s = some y → a ∈ y.frames.map Frame.act)
    (ne : a ≠ f.act) (fn : SourceFn) (p : SPos) (pi : PosInfo) (n : String) :
    InScope m g fn p pi a n := by
  obtain ⟨_, st, look, _, _, _, tail, head⟩ := ready
  obtain ⟨_, y, found, _, _, _, fs, frames⟩ := atEntry
  have mem := List.mem_of_find?_eq_some look
  obtain ⟨before, after, cut⟩ := h.cut mem head
  have eq := cut.entry mem reach path (List.mem_of_find?_eq_some found)
    ((Lineage.foundId found).trans (Lineage.foundId look).symm) frames same
  have lower := caller y found
  rw [frames, List.map_cons] at lower
  have read : g.readAct = reaching g.point.inside g.act := by
    change g.point.callAct?.getD (reaching g.point.inside g.act) = _
    rw [ordinary]
    rfl
  rw [read] at cut
  exact InScope.lower h (reach.trans path) rows mem cut
    (eq.symm ▸ (List.mem_cons.mp lower).resolve_left ne) fn p pi n

#print axioms InScope.fromEntry

/-- A recorded place can outlive its activation. A dropped activation
has neither a running exchange nor any remaining slot. -/
theorem InScope.settled {b : Started SiteCode} {env : Env}
    (h : Located b.code m) (reach : Reaches b env (Machine.start b) m)
    (rows : RowsStayLocalIn b env m) (gone : FrameReach.Settled b m a)
    (g : Frame SourcePt) (fn : SourceFn) (p : SPos) (pi : PosInfo) (n : String) :
    InScope m g fn p pi a n := by
  rcases gone with lent | ⟨_, absent⟩
  · exact InScope.caller reach rows h lent g fn p pi n
  refine .inr ⟨?_, ?_⟩
  · rintro ⟨y, hy, f, hf, rfl, _⟩
    exact absent (h.inv.alive y hy _ (owned_frame hf))
  · intro q eq v get
    have same := viewNames_injective m.running _ _ (eq.trans (h.absent absent n).symm)
    subst q
    exact False.elim (absent (h.inv.inv.bound a n (by rw [get]; rfl)))

#print axioms Cut.older
#print axioms InScope.settled
#print axioms Located.cut
#print axioms InScope.lower

end Kernel.DescribeProof.MemberStacks
