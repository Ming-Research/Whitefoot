module

public import Whitefoot.MemberInputs
public import Whitefoot.MemberRowReading
public import Whitefoot.ConcurrencyProof.SerialApart

/-!
# Where a member's names live

Classify a stack activation by the base of its innermost enclosing group.
Following an inherited name goes down the stack within that class. A
member that keeps a name is its own home even when a sibling has a copy.
-/

@[expose] public section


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
        exact ⟨⟨f, List.mem_cons_self, rfl, by rw [inside]⟩,
          fun n => ⟨f, List.mem_cons_self, rfl, by rw [inside], by rw [inside]⟩⟩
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
  have same : s = t := SerialSites.nodup_inj inv.nd s hs t ht id
  subst t
  have nd := (List.nodup_append.mp (inv.once s hs)).1
  rw [FrameReach.keys, List.map_map] at nd
  exact SerialSites.nodup_inj nd f hf g hg eq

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
  straight : ∀ s ∈ m.strands, s.reach.redirect = []

theorem located {b : Started SiteCode} {ty : SourceTyping} {env : Env}
    (accepts : sourceRejections b.code.base.params b.code.base.source ty = []) (formed : SitesFormed b.code)
    (texts : ReaderTexts b.code.base.params b.code.base.source)
    (once : ty.SettlesAsRows b.code.base.params b.code.base.source) (reach : Reaches b env (Machine.start b) m)
    (none_ : NoneTaken m) : Located b.code m := by
    have good := goodFor (tracked_keeps accepts formed texts once) reach (.refl _) none_
    refine ⟨FrameReach.struct_reaches reach, fun s hs => (good.stands s hs).stack, ?_⟩
    intro s hs
    unfold Strand.reach
    split <;> exact (good.stands s hs).straight

theorem Located.live (h : Located c m) (r : Root) :
    m.store.rootExists (viewNames m.running r) = m.store.rootExists r := by
  refine viewNames_live (fun x hx => ?_) r
  obtain ⟨s, hs, mem⟩ := List.mem_flatMap.mp hx
  obtain ⟨base, homes⟩ := running_homes (h.stack s hs) mem
  have alive : ∀ {a b}, AtBase s.frames b a → a ∈ m.store.acts := by
    rintro a b ⟨f, hf, rfl, _⟩
    exact h.inv.alive s hs _ (owned_frame hf)
  exact ⟨alive base, fun n => alive (homes n).base⟩

theorem Located.distinct (h : Located c m) : BasesApart m.running := by
  have go : ∀ ss : List (Strand SourcePt), ss ⊆ m.strands → (ss.map (·.id)).Nodup →
      BasesApart (ss.flatMap fun s => runningMembers s.frames) := by
    intro ss
    induction ss with
    | nil => exact fun _ _ => List.Pairwise.nil
    | cons s ss ih =>
      intro sub nd
      obtain ⟨notin, tail⟩ := List.nodup_cons.mp nd
      have hs := sub List.mem_cons_self
      have sub' : ss ⊆ m.strands := fun _ ht => sub (List.mem_cons_of_mem _ ht)
      rw [List.flatMap_cons]
      refine List.pairwise_append.mpr ⟨stack_apart _, ih sub' tail, ?_⟩
      intro x hx y hy same
      obtain ⟨t, ht, hy⟩ := List.mem_flatMap.mp hy
      obtain ⟨f, hf, a, _⟩ := (running_homes (h.stack s hs) hx).1
      obtain ⟨g, hg, b, _⟩ := (running_homes (h.stack t (sub' ht)) hy).1
      have eq := (h.inv.apart s hs t (sub' ht) _ (owned_frame hf)).1 _ (owned_frame hg)
        (congrArg Prod.fst (a.trans (same.trans b.symm)))
      exact notin (List.mem_map.mpr ⟨t, ht, eq.symm⟩)
  exact go _ (fun _ e => e) h.inv.nd

def Family (m : Machine SourcePt) (base a : ActId) : Prop :=
  ∃ st ∈ m.strands, AtBase st.frames base a

theorem Located.unique (h : Located c m) {a b d : ActId} (x : Family m a d) (y : Family m b d) : a = b := by
  obtain ⟨s, hs, f, hf, fa, eq⟩ := x
  obtain ⟨t, ht, g, hg, ga, eq'⟩ := y
  have fg := unique_frame h.inv hs ht hf hg (fa.trans ga.symm)
  subst g
  exact eq.symm.trans eq'

theorem Located.family (h : Located c m) {x : ActId × MemberAt} (hx : x ∈ m.running) :
    Family m x.2.base x.2.base ∧ ∀ n, Family m x.2.base (x.2.home x.1 n) := by
  obtain ⟨s, hs, mem⟩ := List.mem_flatMap.mp hx
  obtain ⟨base, homes⟩ := running_homes (h.stack s hs) mem
  exact ⟨⟨s, hs, base⟩, fun n => ⟨s, hs, (homes n).base⟩⟩

theorem Located.apart (h : Located c m) {xs ys : Members} {own : ActId} {w : MemberAt}
    (running : m.running = xs ++ (own, w) :: ys) :
    ∀ y ∈ xs ++ ys, w.ApartFrom own y := by
  have different := h.distinct
  unfold BasesApart at different
  rw [running, List.pairwise_append, List.pairwise_cons] at different
  intro y hy n
  have ne : w.base ≠ y.2.base := by
    rcases List.mem_append.mp hy with l | r
    · exact Ne.symm (different.2.2 y l _ List.mem_cons_self)
    · exact different.2.1.1 y r
  obtain ⟨a, b⟩ := h.family (x := (own, w)) (by rw [running]; simp)
  obtain ⟨d, e⟩ := h.family (x := y) (by
    rw [running]
    exact List.mem_append.mpr ((List.mem_append.mp hy).imp_right (List.mem_cons_of_mem _)))
  have sep : ∀ {i j}, Family m w.base i → Family m y.2.base j → i ≠ j :=
    fun p q eq => ne (h.unique (eq ▸ p) q)
  exact ⟨ne, sep a (e n), sep (b n) d, sep (b n) (e n)⟩

theorem Located.parent (h : Located c m) {s : Strand SourcePt} (hs : s ∈ m.strands)
    {f : Frame SourcePt} (hf : f ∈ s.frames) {w : MemberAt} (inside : f.point.inside = some w) :
    ∃ g ∈ s.frames, g.point.callAct? = none ∧ Parent w g.point.inside g.act := by
  obtain ⟨pre, post, split⟩ := List.append_of_mem hf
  have tail : Stacked (Tracked c) (f :: post) := (h.stack s hs).suffix ⟨pre, split.symm⟩
  obtain ⟨g, mem, rest⟩ := tail.1.2 w inside
  exact ⟨g, by rw [split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ mem), rest⟩

/-- Targets of private inputs can be reference variables. The declaration
frame fixes the name whether or not the variable currently holds a value. -/
theorem Located.privateInput (h : Located c m) {s : Strand SourcePt} (hs : s ∈ m.strands)
    {f : Frame SourcePt} (hf : f ∈ s.frames) {w : MemberAt} (inside : f.point.inside = some w)
    {x : String × Held} (hx : x ∈ w.inputs) :
    ∃ n a, x = ("%arg." ++ n, Held.ref (Place.binding a n)) ∧ AtHome s.frames w.base a n := by
  obtain ⟨g, hg, _, p⟩ := h.parent hs hf inside
  obtain ⟨ns, outer⟩ := p.outer
  obtain ⟨n, _, eq⟩ := MemberInputs.input outer hx
  exact ⟨n, _, eq, p.base.symm ▸ (locations (h.stack s hs) hg).2 n⟩

theorem Located.running (h : Located c m) {s : Strand SourcePt} (hs : s ∈ m.strands)
    {f : Frame SourcePt} {fs : Frames} (head : s.frames = f :: fs) {w : MemberAt}
    (inside : f.point.inside = some w) :
    ∃ xs ys, m.running = xs ++ (f.act, w) :: ys ∧ ∀ y ∈ xs ++ ys, w.ApartFrom f.act y := by
  have mem : (f.act, w) ∈ m.running := List.mem_flatMap.mpr ⟨s, hs, by
    rw [head, runningMembers, inside]
    exact List.mem_cons_self⟩
  obtain ⟨xs, ys, eq⟩ := List.append_of_mem mem
  exact ⟨xs, ys, eq, h.apart eq⟩

theorem Located.fixed (h : Located c m) {s : Strand SourcePt} (hs : s ∈ m.strands)
    {f : Frame SourcePt} {fs : Frames} (head : s.frames = f :: fs)
    (plain : f.point.inside = none) (n : String) :
    viewNames m.running (.binding f.act n) = .binding f.act n := by
  have here : Family m f.act f.act :=
    ⟨s, hs, f, by rw [head]; exact List.mem_cons_self, rfl, by rw [plain]; rfl⟩
  have free : ∀ x ∈ m.running, f.act ≠ x.2.base := by
    intro x hx eq
    obtain ⟨t, ht, mem⟩ := List.mem_flatMap.mp hx
    obtain ⟨g, hg, _, inside⟩ := running_frame mem
    obtain ⟨pre, post, split⟩ := List.append_of_mem hg
    have tail : Stacked (Tracked c) (g :: post) := (h.stack t ht).suffix ⟨pre, split.symm⟩
    have site : g.point.memberOf = some (x.2.fn, x.2.region, x.2.base) := by
      cases role : g.point.caller with
      | none => simp [SourcePt.inside, role] at inside
      | some caller =>
        cases caller <;> simp [SourcePt.inside, role] at inside <;>
          simp [SourcePt.memberOf, SourcePt.callAct?, SourcePt.inside, role, inside]
    obtain ⟨k, hk, act⟩ := linked_base (Tracked.links tail) site
    have kt : k ∈ t.frames := by rw [split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hk)
    have same := (h.inv.apart s hs t ht _ (owned_frame (f := f) (by rw [head]; exact List.mem_cons_self))).1
      _ (owned_frame kt) (congrArg Prod.fst (eq.trans act.symm))
    have st := SerialSites.nodup_inj h.inv.nd s hs t ht same
    subst t
    have nd := (List.nodup_append.mp (h.inv.once s hs)).1
    rw [FrameReach.keys, head, List.map_cons, List.map_cons, List.nodup_cons] at nd
    apply nd.1
    have sub : post <:+ fs := by
      cases pre with
      | nil => rw [head] at split; cases split; exact List.suffix_refl _
      | cons a pre =>
        rw [head, List.cons_append] at split
        exact ⟨pre ++ [g], by simp [(List.cons.inj split).2]⟩
    exact List.mem_map.mpr ⟨FrameReach.key k, List.mem_map_of_mem (sub.subset hk), act.trans eq.symm⟩
  suffices ∀ xs : Members, xs ⊆ m.running → viewNames xs (.binding f.act n) = .binding f.act n from
    this _ (fun _ hx => hx)
  intro xs
  induction xs with
  | nil => exact fun _ => rfl
  | cons x xs ih =>
    intro sub
    have mem := sub List.mem_cons_self
    have ne := free x mem
    have other : f.act ≠ x.2.home x.1 n := fun eq => ne (h.unique (eq ▸ here : Family m f.act (x.2.home x.1 n))
      ((h.family mem).2 n))
    have keep : x.2.exchange x.1 (.binding f.act n) = .binding f.act n := by
      simp [MemberAt.exchange, swapOwner, ne, other]
    exact (congrArg (viewNames xs) keep).trans (ih fun _ hx => sub (List.mem_cons_of_mem _ hx))

open MemberSelections in
theorem Located.calleeRow (h : Located c m) {s : Strand SourcePt} (hs : s ∈ m.strands)
    {f : Frame SourcePt} {fs : Frames} (head : s.frames = f :: fs)
    (rd : RowsAlong.ReaderFollows c.base.params) (site : c.siteAt f.point = none)
    (caller : f.point.caller = none) (ord : Ordinary c f.point) :
    let g := viewNames m.running
    let u := sourceRowOf c.base.params c.base.source posInfo f.point f.act
    NamedRows g (fun _ => True) (fun _ _ => False) (RowsAlong.ControlAlong g)
      s.reach m.store m.asSource.store (c.rowAt f.point f.act) u ∧
    ResultAlong g (fun _ => True) (fun _ _ => False) (RowsAlong.ControlAlong g)
      (execRow s.reach (c.rowAt f.point f.act) m.store []) (execRow s.reach u m.asSource.store []) :=
  callee (h.fixed hs head (by simp [SourcePt.inside, caller])) h.live rd (h.straight s hs) site caller ord

open MemberSelections in
theorem Located.memberRow (h : Located c m) {s : Strand SourcePt} (hs : s ∈ m.strands)
    {f : Frame SourcePt} {fs : Frames} (head : s.frames = f :: fs) {w : MemberAt}
    (held : ∀ r v, m.store.root? r = some v → ∀ n, .binding f.act n ∈ v.rootsNamed → w.home f.act n = f.act)
    (rd : RowsAlong.ReaderFollows c.base.params) (site : c.siteAt f.point = none)
    (caller : f.point.caller = some (.member w)) (has : c.hasMember w = true)
    (phase : f.point.phase ≠ memberReturnPhase) (ord : Ordinary c.marking {f.point with caller := none}) :
    ∃ xs ys, m.running = xs ++ (f.act, w) :: ys ∧ (∀ y ∈ xs ++ ys, w.ApartFrom f.act y) ∧
      let u := sourceRowOf c.marking.base.params c.base.source posInfo {f.point with caller := none} w.base
      let g := viewNames m.running
      let d := viewNames (xs ++ ys) ∘ w.inBase f.act
      let C := RowsAlong.ControlAlong d
      NamedRows g (MemberAt.Sound g d) (MemberAt.Refused C) (w.Ends f.act C)
        s.reach m.store m.asSource.store (c.rowAt f.point f.act) u ∧
      ResultAlong g (MemberAt.Sound g d) (MemberAt.Refused C) (w.Ends f.act C)
        (execRow s.reach (c.rowAt f.point f.act) m.store []) (execRow s.reach u m.asSource.store []) := by
  obtain ⟨xs, ys, running, apart⟩ := h.running hs head (w := w) (by simp [SourcePt.inside, caller])
  exact ⟨xs, ys, running, apart, MemberSelections.member running apart h.live held rd (h.straight s hs)
    site caller has phase ord⟩

#print axioms Located.memberRow
#print axioms Located.calleeRow
#print axioms located
#print axioms Located.live
#print axioms Located.apart
#print axioms Located.privateInput
#print axioms Located.fixed

end Kernel.DescribeProof.MemberStacks
