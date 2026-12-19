import Whitefoot.ConcurrencyProof.MemberOrdinaryPath

/-! # Replacing the strand that took a step

Separate the data changes and any births from replacement of the
strand. A still active member keeps its parent's join blocked, so an
update of another strand cannot remove the source of its inherited reach.
-/

namespace Kernel.Ordinary

variable {P : Type} {m u v t : Machine P} {a b d : Strand P} {x y : StrandId}

theorem Index.unique (idx : Index u) (ha : a ∈ u.strands) (hb : b ∈ u.strands)
    (id : a.id = b.id) : a = b := by
  have found := idx.lookup a ha
  rw [id, idx.lookup b hb] at found
  exact (Option.some.inj found).symm

theorem lookupOfUnique
    (one : ∀ a ∈ u.strands, ∀ b ∈ u.strands, a.id = b.id → a = b)
    (ha : a ∈ u.strands) : u.strand? a.id = some a := by
  cases found : u.strand? a.id with
  | none => simpa using List.find?_eq_none.mp found a ha
  | some b => rw [one b (List.mem_of_find?_eq_some found) a ha (idOf found)]

theorem inserted (ha : a ∈ v.strands) (id : b.id = a.id) : b ∈ (v.setStrand b).strands := by
  exact List.mem_map.mpr ⟨a, ha, by simp [id]⟩

theorem untouched (ha : a ∈ v.strands) (ne : a.id ≠ b.id) : a ∈ (v.setStrand b).strands :=
  List.mem_map.mpr ⟨a, ha, by simp [ne]⟩

theorem replacement (hd : d ∈ (v.setStrand b).strands) :
    d = b ∨ d ∈ v.strands ∧ d.id ≠ b.id := by
  obtain ⟨x, hx, eq⟩ := List.mem_map.mp hd
  change (if x.id == b.id then b else x) = d at eq
  split at eq
  · exact .inl eq.symm
  · rename_i different
    subst d
    exact .inr ⟨hx, by simpa using different⟩

theorem Index.replace (idx : Index v) (ha : a ∈ v.strands) (id : b.id = a.id)
    (member : b.member = a.member) (frames : ∀ f ∈ b.frames, Known v f.origin) :
    Index (v.setStrand b) := by
  have unchanged (d : Strand P) (mem : d ∈ (v.setStrand b).strands) :
      ∃ e ∈ v.strands, d.id = e.id ∧ d.member = e.member := by
    rcases replacement mem with rfl | ⟨hd, _⟩
    · exact ⟨a, ha, id, member⟩
    · exact ⟨d, hd, rfl, rfl⟩
  refine ⟨?_, ?_, ?_, idx.members, ?_, idx.objects⟩
  · intro d hd
    apply lookupOfUnique _ hd
    intro e he f hf eq
    rcases replacement he with rfl | ⟨he, ne⟩ <;>
      rcases replacement hf with rfl | ⟨hf, nf⟩
    · rfl
    · exact (nf eq.symm).elim
    · exact (ne eq).elim
    · exact idx.unique he hf eq
  · intro d hd
    obtain ⟨e, he, eq, _⟩ := unchanged d hd
    rw [eq]
    exact idx.ids e he
  · intro d hd
    rcases replacement hd with rfl | ⟨hd, _⟩
    · exact frames
    · exact idx.frames _ hd
  · rintro s k listed ⟨d, look, plain⟩
    obtain ⟨e, he, eq, key⟩ := unchanged d (List.mem_of_find?_eq_some look)
    apply idx.apart s k listed
    exact ⟨e, by rw [← idOf look, eq]; exact idx.lookup _ he, key.symm.trans plain⟩

structure Current (m u : Machine P) (a : Strand P) : Prop where
  state : State m u
  counted : HandlesCountedIn u
  mem : a ∈ u.strands
  active : a.completed = false
  ready : ∀ d ∈ u.strands, d.completed = false → ¬ Parent m d a

theorem Current.ok (cur : Current m u a) : StrandOK m a := cur.state.strands a cur.mem

/-- A data change followed by zero or more launches. The running
strand is still in the table, with its original frames. -/
structure Stage (m u : Machine P) (a : Strand P) (v : Machine P) : Prop where
  index : Index v
  refs : Refs m v.store
  keep : ∀ d ∈ u.strands, d ∈ v.strands
  members : ∀ p ∈ u.members, p ∈ v.members
  log : Emits (u.originOf a.id) (Issued m u a) u.trace v.trace
  zero : ∀ o, Zero u o → Zero v o
  live : ∀ o, Live u o → ¬ Zero u o → Live v o
  acts : ∀ act, ¬ (act ∈ u.store.acts ↔ act ∈ v.store.acts) → Changes u (u.originOf a.id) act

/-- A new strand belongs to the new join if it is a member. The
result destination of a context belongs to its starting frame. -/
structure NewStrand (m : Machine P) (b d : Strand P) : Prop where
  ok : StrandOK m d
  pending : d.pending = []
  holding : d.holding = []
  mode : d.mode = .run
  within : d.member = false → d.within = []
  parent : d.member = true → Parent m d b

def Added (m u v : Machine P) (b : Strand P) : Prop :=
  ∀ d ∈ v.strands, d ∈ u.strands ∨ NewStrand m b d

structure Resume (m u : Machine P) (a : Strand P) (v : Machine P) (b : Strand P) : Prop where
  id : b.id = a.id
  member : b.member = a.member
  within : b.within = a.within
  frames : ∀ f ∈ b.frames, Known v f.origin
  ok : StrandOK m b
  pending : ∀ p ∈ b.pending, Owed m v b p
  live : ∀ o, o ∈ b.holding ∨ b.mode.begun o = true → Live v o
  exclusive : ∀ d ∈ u.strands, ∀ o, o ∈ b.holding → o ∈ d.holding → b.id = d.id

theorem Current.holder (cur : Current m u a) (stage : Stage m u a v)
    {d : Strand P} (mem : d ∈ u.strands) {o : ObjId}
    (held : o ∈ d.holding ∨ d.mode.begun o = true) : Live v o :=
  stage.live o (cur.state.live _ mem _ held) (cur.state.positive cur.counted mem held)

private theorem Current.parent (cur : Current m u a) (stage : Stage m u a v)
    (resume : Resume m u a v b) (mem : d ∈ u.strands) (active : d.completed = false)
    (member : d.member = true) :
    ∃ p ∈ (v.setStrand b).strands, Parent m d p := by
  obtain ⟨p, hp, par⟩ := cur.state.parent _ mem active member
  have ne : p.id ≠ b.id := by
    intro eq
    have same := cur.state.index.unique hp cur.mem (eq.trans resume.id)
    subst p
    exact cur.ready d mem active par
  exact ⟨p, untouched (stage.keep p hp) ne, par⟩

private theorem Current.parents (cur : Current m u a) (stage : Stage m u a v)
    (resume : Resume m u a v b) (added : Added m u v b) :
    ∀ d ∈ (v.setStrand b).strands, d.completed = false → d.member = true →
      ∃ p ∈ (v.setStrand b).strands, Parent m d p := by
  intro d hd active member
  rcases replacement hd with rfl | ⟨mem, _⟩
  · obtain ⟨p, hp, rel⟩ := cur.parent stage resume cur.mem cur.active (resume.member.symm.trans member)
    obtain ⟨shorter, same, ⟨ids, cs, next, mode, child⟩, pending, inherited, alive⟩ := rel
    refine ⟨p, hp, ?_, ?_, ⟨ids, cs, next, mode, ?_⟩, pending, resume.within.trans inherited, alive⟩
    · rw [resume.id]
      exact shorter
    · rw [resume.id]
      exact same
    · rw [resume.id]
      exact child
  · rcases added d mem with old | fresh
    · exact cur.parent stage resume old active member
    · exact ⟨b, inserted (stage.keep _ cur.mem) resume.id, fresh.parent member⟩

private theorem Current.exclusive (cur : Current m u a) (resume : Resume m u a v b)
    (added : Added m u v b) :
    ∀ e ∈ (v.setStrand b).strands, ∀ d ∈ (v.setStrand b).strands,
      ∀ o, o ∈ e.holding → o ∈ d.holding → e.id = d.id := by
  have classify (d : Strand P) (hd : d ∈ (v.setStrand b).strands) (o : ObjId)
      (held : o ∈ d.holding) : d = b ∨ d ∈ u.strands := by
    rcases replacement hd with eq | ⟨mem, _⟩
    · exact .inl eq
    rcases added d mem with old | fresh
    · exact .inr old
    · rw [fresh.holding] at held
      cases held
  intro e he d hd o left right
  rcases classify e he o left with rfl | old <;> rcases classify d hd o right with rfl | prior
  · rfl
  · exact resume.exclusive _ prior o left right
  · exact (resume.exclusive _ old o right left).symm
  · exact cur.state.exclusive _ old _ prior o left right

theorem Current.finish (cur : Current m u a) (stage : Stage m u a v)
    (resume : Resume m u a v b) (added : Added m u v b) : Move m u (v.setStrand b) a.id := by
  have present := stage.keep _ cur.mem
  have idx := stage.index.replace present resume.id resume.member resume.frames
  refine ⟨⟨idx, stage.refs, ?_, ?_, cur.parents stage resume added, ?_, ?_,
    cur.exclusive resume added⟩, stage.members, ?_,
    ⟨a, cur.state.index.lookup _ cur.mem, cur.active, stage.log⟩, stage.acts⟩
  · intro d hd
    rcases replacement hd with rfl | ⟨mem, _⟩
    · exact resume.ok
    rcases added d mem with old | fresh
    · exact cur.state.strands _ old
    · exact fresh.ok
  · intro d hd p hp
    rcases replacement hd with rfl | ⟨mem, _⟩
    · exact (resume.pending p hp).move (fun _ z => z) rfl rfl rfl
    rcases added d mem with old | fresh
    · exact (cur.state.pending d old p hp).move stage.zero rfl rfl rfl
    · rw [fresh.pending] at hp
      cases hp
  · intro d hd plain
    rcases replacement hd with rfl | ⟨mem, _⟩
    · exact resume.within.trans (cur.state.within _ cur.mem (resume.member.symm.trans plain))
    rcases added d mem with old | fresh
    · exact cur.state.within _ old plain
    · exact fresh.within plain
  · intro d hd o held
    rcases replacement hd with rfl | ⟨mem, _⟩
    · exact resume.live o held
    rcases added d mem with old | fresh
    · exact cur.holder stage old held
    · simp [fresh.holding, fresh.mode, Mode.begun] at held
  · rintro x ⟨d, found, plain⟩
    have mem := List.mem_of_find?_eq_some found
    rw [← idOf found]
    by_cases eq : d.id = b.id
    · have same := cur.state.index.unique mem cur.mem (eq.trans resume.id)
      subst d
      exact ⟨b, by rw [← resume.id]; exact idx.lookup _ (inserted present resume.id),
        resume.member.trans plain⟩
    · exact ⟨d, idx.lookup _ (untouched (stage.keep d mem) eq), plain⟩

theorem setCountsAt (u : Machine P) (x : StrandId) (c : Counts) (y : StrandId) :
    (u.setCounts x c).counts y = if y = x then c else u.counts y := by
  by_cases eq : y = x
  · subst y
    simp [Machine.setCounts, Machine.counts]
  · have miss : (x == y) = false := by simp [Ne.symm eq]
    have keep : ∀ p : StrandId × Counts, (p.1 == y) = true → (p.1 != x) = true := by
      intro p he
      simp [beq_iff_eq.mp he, eq]
    simp only [Machine.setCounts, Machine.counts, List.find?_cons, miss,
      ↓reduceIte, eq]
    rw [own_find?_filter_of_keeps (fun p : StrandId × Counts => p.1 != x) (·.1 == y) keep]

theorem Known.later (known : Known u x)
    (later : ∀ y, (u.counts y).started ≤ (v.counts y).started) : Known v x :=
  fun y i pre => Nat.lt_of_lt_of_le (known y i pre) (later y)

theorem Index.data (idx : Index u) (strands : v.strands = u.strands)
    (members : v.members = u.members)
    (later : ∀ y, (u.counts y).started ≤ (v.counts y).started)
    (objects : ∀ o, v.obj? o ≠ none → o.2 < (v.counts o.1).creations) : Index v := by
  refine ⟨?_, ?_, ?_, ?_, ?_, objects⟩
  · simpa only [Machine.strand?, strands] using idx.lookup
  · rw [strands]
    exact fun a ha => (idx.ids a ha).later later
  · rw [strands]
    exact fun a ha f hf => (idx.frames a ha f hf).later later
  · rw [members]
    exact fun y k mem => (idx.members y k mem).later later
  · simpa only [Compatible, IsContext, Machine.strand?, strands, members] using idx.apart

theorem Built.counts {new : Option ObjId} (h : Built m u a v new) (x : StrandId) :
    v.counts x = u.counts x := by simp only [Machine.counts, h.origins]

theorem Built.stage (h : Built m u a v) (idx : Index u) : Stage m u a v := by
  refine ⟨idx.data h.strands h.members ?_ ?_, h.refs, ?_, ?_, h.log, h.zero, h.live, ?_⟩
  · intro y
    rw [h.counts]
    exact Nat.le_refl _
  · intro o present
    rw [h.counts]
    exact idx.objects o (fun miss => present (h.absent o (by simp) miss))
  · rw [h.strands]
    exact fun _ mem => mem
  · rw [h.members]
    exact fun _ mem => mem
  · rw [h.acts]
    exact fun _ ne => (ne Iff.rfl).elim

theorem Built.created {o : StrandId} (h : Built m u a v (some (o, (u.counts o).creations)))
    (idx : Index u) :
    Stage m u a (v.setCounts o { u.counts o with creations := (u.counts o).creations + 1 }) := by
  refine ⟨idx.data h.strands h.members ?_ ?_, h.refs, ?_, ?_, h.log, h.zero, h.live, ?_⟩
  · intro y
    rw [setCountsAt, h.counts]
    split
    · subst y; exact Nat.le_refl _
    · exact Nat.le_refl _
  · intro q present
    change v.obj? q ≠ none at present
    rw [setCountsAt, h.counts]
    by_cases eq : some (o, (u.counts o).creations) = some q
    · cases eq
      simp
    have less := idx.objects q (fun miss => present (h.absent q eq miss))
    split
    · rename_i same
      rw [same] at less
      exact Nat.lt_succ_of_lt less
    · exact less
  · exact fun d mem => by change d ∈ v.strands; rw [h.strands]; exact mem
  · exact fun p mem => by change p ∈ v.members; rw [h.members]; exact mem
  · intro act ne
    apply False.elim
    apply ne
    change act ∈ u.store.acts ↔ act ∈ v.store.acts
    rw [h.acts]

theorem Stage.counts (stage : Stage m u a v) (o : StrandId) (c : Counts)
    (started : c.started = (v.counts o).started)
    (creates : c.creations = (v.counts o).creations) :
    Stage m u a (v.setCounts o c) := by
  refine ⟨stage.index.data rfl rfl ?_ ?_, stage.refs, stage.keep, stage.members,
    stage.log, stage.zero, stage.live, stage.acts⟩
  · intro y
    rw [setCountsAt]
    split
    · subst y; exact Nat.le_of_eq started.symm
    · exact Nat.le_refl _
  · intro q present
    have bound := stage.index.objects q present
    rw [setCountsAt]
    split
    · rename_i same
      rw [same] at bound
      rw [creates]
      exact bound
    · exact bound

theorem Stage.store (stage : Stage m u a v) {s : Store} (refs : Refs m s)
    (acts : ∀ act, ¬ (act ∈ v.store.acts ↔ act ∈ s.acts) → Changes u (u.originOf a.id) act) :
    Stage m u a { v with store := s } := by
  refine ⟨stage.index.data rfl rfl (fun _ => Nat.le_refl _) stage.index.objects, refs,
    stage.keep, stage.members, stage.log, stage.zero, stage.live, ?_⟩
  intro act change
  by_cases old : act ∈ u.store.acts ↔ act ∈ v.store.acts
  · exact acts act (fun h => change (old.trans h))
  · exact stage.acts act old

theorem Stage.emit (stage : Stage m u a v) (cur : Current m u a) (ks : List EvKind)
    (ok : ∀ k ∈ ks, Checks (Issued m u a) k) : Stage m u a (v.emit a.id ks) := by
  have log := Emits.emit v a.id ks ok
  have same : v.originOf a.id = u.originOf a.id := by
    rw [Machine.originOf, Machine.originOf, stage.index.lookup _ (stage.keep a cur.mem),
        cur.state.index.lookup _ cur.mem]
  rw [same] at log
  have events := stage.log.trans log
  unfold Machine.emit at events ⊢
  by_cases recd : v.record = true <;> simp only [recd, ↓reduceIte] at events ⊢ <;>
    exact ⟨stage.index.data rfl rfl (fun _ => Nat.le_refl _) stage.index.objects,
      stage.refs, stage.keep, stage.members, events, stage.zero, stage.live, stage.acts⟩

theorem Move.commit (h : Move m u v x) (eff : List Effect) : Move m u (Kernel.commit v eff) x := by
  have state := h.state
  exact ⟨⟨state.index.data rfl rfl (fun _ => Nat.le_refl _) state.index.objects,
    state.refs, state.strands,
    fun d hd p hp => (state.pending d hd p hp).move (fun _ z => z) rfl rfl rfl,
    state.parent, state.within, state.live, state.exclusive⟩,
    h.members, h.contexts, h.trace, h.acts⟩

end Kernel.Ordinary
