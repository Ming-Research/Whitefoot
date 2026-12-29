import Whitefoot.MemberInputs

/-!
# Where a member's names live

Classify a stack activation by the base of its innermost enclosing group.
Following an inherited name goes down the stack within that class. A
member that keeps a name is its own home even when a sibling has a copy.
-/

namespace Kernel.DescribeProof.MemberStacks

variable {c : SiteCode} {m : Machine SourcePt}

abbrev Frames := List (Frame SourcePt)
abbrev Members := List (ActId × MemberAt)

def AtBase (fs : Frames) (base a : ActId) : Prop :=
  ∃ g ∈ fs, g.act = a ∧ reaching g.point.inside g.act = base

def AtHome (fs : Frames) (base a : ActId) (n : String) : Prop :=
  ∃ g ∈ fs, g.act = a ∧ reaching g.point.inside g.act = base ∧ homeIn g.point.inside g.act n = a

theorem AtHome.base {fs b a n} (h : AtHome fs b a n) : AtBase fs b a :=
  let ⟨g, mem, act, same, _⟩ := h
  ⟨g, mem, act, same⟩

theorem locations {fs : Frames} (stack : Stacked (Tracked c) fs) {f : Frame SourcePt} (mem : f ∈ fs) :
    let b := reaching f.point.inside f.act
    AtBase fs b b ∧ ∀ n, AtHome fs b (homeIn f.point.inside f.act n) n := by
  induction fs generalizing f with
  | nil => cases mem
  | cons g rest ih =>
    obtain ⟨⟨_, parent⟩, tail⟩ := stack
    have lift : ∀ {a b}, AtBase rest b a → AtBase (g :: rest) b a := by
      rintro a b ⟨x, hx, h⟩
      exact ⟨x, List.mem_cons_of_mem _ hx, h⟩
    have more : ∀ {a b n}, AtHome rest b a n → AtHome (g :: rest) b a n := by
      rintro a b n ⟨x, hx, h⟩
      exact ⟨x, List.mem_cons_of_mem _ hx, h⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · cases inside : f.point.inside with
      | none =>
        exact ⟨⟨f, List.mem_cons_self, rfl, by rw [inside]; rfl⟩,
          fun n => ⟨f, List.mem_cons_self, rfl, by rw [inside]; rfl, by rw [inside]; rfl⟩⟩
      | some w =>
        obtain ⟨x, hx, _, h⟩ := parent w inside
        obtain ⟨ns, seen⟩ := h.seen
        obtain ⟨base, names⟩ := ih tail hx
        change AtBase _ w.base w.base ∧ ∀ n, AtHome _ w.base (w.home f.act n) n
        rw [h.base]
        refine ⟨lift base, fun n => ?_⟩
        rcases MemberInputs.home (own := f.act) seen n with own | outer
        · rw [own]
          exact ⟨f, List.mem_cons_self, rfl, by rw [inside]; exact h.base, by rw [inside]; exact own⟩
        · rw [outer]
          exact more (names n)
    · obtain ⟨base, names⟩ := ih tail mem
      exact ⟨lift base, fun n => more (names n)⟩

theorem running_frame {fs : Frames} {x : ActId × MemberAt} (mem : x ∈ runningMembers fs) :
    ∃ f ∈ fs, f.act = x.1 ∧ f.point.inside = some x.2 := by
  induction fs with
  | nil => cases mem
  | cons f fs ih =>
    simp only [runningMembers] at mem
    cases e : f.point.inside with
    | none =>
      rw [e] at mem
      obtain ⟨g, hg, h⟩ := ih mem
      exact ⟨g, List.mem_cons_of_mem _ hg, h⟩
    | some w =>
      rw [e] at mem
      rcases List.mem_cons.mp mem with rfl | rest
      · exact ⟨f, List.mem_cons_self, rfl, e⟩
      · obtain ⟨g, hg, h⟩ := ih (List.mem_filter.mp rest).1
        exact ⟨g, List.mem_cons_of_mem _ hg, h⟩

theorem running_homes {fs : Frames} (stack : Stacked (Tracked c) fs) {x : ActId × MemberAt}
    (mem : x ∈ runningMembers fs) :
    AtBase fs x.2.base x.2.base ∧ ∀ n, AtHome fs x.2.base (x.2.home x.1 n) n := by
  obtain ⟨f, hf, act, inside⟩ := running_frame mem
  have h := locations stack hf
  rw [inside, act] at h
  exact h

theorem owned_frame {st : Strand SourcePt} {f : Frame SourcePt} (mem : f ∈ st.frames) :
    f.act ∈ FrameReach.owned st :=
  List.mem_append_left _ (List.mem_map.mpr ⟨FrameReach.key f, List.mem_map_of_mem mem, rfl⟩)

theorem unique_frame (inv : FrameReach.Struct m) {s t : Strand SourcePt} (hs : s ∈ m.strands)
    (ht : t ∈ m.strands) {f g : Frame SourcePt} (hf : f ∈ s.frames) (hg : g ∈ t.frames)
    (eq : f.act = g.act) : f = g := by
  have id := (inv.apart s hs t ht _ (owned_frame hf)).1 _ (owned_frame hg) (congrArg Prod.fst eq)
  have same : s = t := List.inj_on_of_nodup_map inv.nd hs ht id
  subst t
  have nd := (List.nodup_append.mp (inv.once s hs)).1
  rw [FrameReach.keys, List.map_map] at nd
  exact List.inj_on_of_nodup_map nd hf hg eq

def BasesApart (xs : Members) : Prop := xs.Pairwise fun x y => x.2.base ≠ y.2.base

theorem stack_apart (fs : Frames) : BasesApart (runningMembers fs) := by
  induction fs with
  | nil => exact List.Pairwise.nil
  | cons f fs ih =>
    rw [runningMembers]
    split
    · refine List.pairwise_cons.mpr ⟨fun x hx => ?_, List.Pairwise.filter _ ih⟩
      exact Ne.symm (by simpa using (List.mem_filter.mp hx).2)
    · exact ih

structure Located (c : SiteCode) (m : Machine SourcePt) : Prop where
  inv : FrameReach.Struct m
  stack : ∀ s ∈ m.strands, Stacked (Tracked c) s.frames

theorem located {b : Started SiteCode} {ty : SourceTyping} {env : Env}
    (accepts : sourceRejections b.code.base.params b.code.base.source ty = []) (formed : SitesFormed b.code)
    (texts : ReaderTexts b.code.base.params b.code.base.source)
    (once : ty.SettlesAsRows b.code.base.params b.code.base.source) (reach : Reaches b env (Machine.start b) m)
    (none_ : NoneTaken m) : Located b.code m :=
  ⟨FrameReach.struct_reaches reach, fun s hs =>
    ((goodFor (tracked_keeps accepts formed texts once) reach (.refl _) none_).stands s hs).stack⟩

theorem Located.live (h : Located c m) (r : Root) :
    m.store.rootExists (viewNames m.running r) = m.store.rootExists r := by
  refine viewNames_live (fun x hx => ?_) r
  obtain ⟨s, hs, mem⟩ := List.mem_flatMap.mp hx
  obtain ⟨base, homes⟩ := running_homes (h.stack s hs) mem
  have alive : ∀ {a b}, AtBase s.frames b a → a ∈ m.store.acts := by
    rintro a b ⟨f, hf, rfl, _⟩
    exact h.inv.alive s hs _ (owned_frame hf)
  exact ⟨alive base, fun n => alive (homes n).base⟩

#print axioms located
#print axioms Located.live

end Kernel.DescribeProof.MemberStacks
