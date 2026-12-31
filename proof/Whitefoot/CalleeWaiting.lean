module

public import Whitefoot.CalleeSuspension

/-! # The saved caller survives all rows above its callee -/

@[expose] public section


namespace Kernel.CalleeRows

open FrameStep

variable {c : Started SiteCode} {E : Env → Prop} {s y : StrandId} {a d owner : ActId}
  {x X : Strand SourcePt} {v : Option Kernel.Begun} {m : Machine SourcePt} {ty : SourceTyping}

/-- The caller and its direct callee, possibly below other frames. -/
inductive Edge (a d : ActId) : List ActId → Prop where
  | top (rest : List ActId) : Edge a d (d :: a :: rest)
  | deeper {rest : List ActId} (b : ActId) (below : Edge a d rest) : Edge a d (b :: rest)

theorem Edge.mem {xs} (edge : Edge a d xs) : a ∈ xs ∧ d ∈ xs := by
  induction edge with
  | top => simp
  | deeper _ _ ih => exact ⟨List.mem_cons_of_mem _ ih.1, List.mem_cons_of_mem _ ih.2⟩

theorem Edge.cons {b xs} (edge : Edge a d (b :: xs)) :
    (b = d ∧ ∃ tail, xs = a :: tail) ∨ Edge a d xs := by
  cases edge with
  | top => exact .inl ⟨rfl, _, rfl⟩
  | deeper _ old => exact .inr old

/-- The physical caller may be a member of the body being tracked. -/
def ReadsFor (a owner : ActId) : Prop :=
  a = owner ∨ a.1.length < owner.1.length

private theorem above {xs : Frames} (edge : Edge owner d (actsOf xs)) :
    ∃ g ∈ xs, g.act = d := by
  obtain ⟨g, mem, eq⟩ := List.mem_map.mp edge.mem.2
  exact ⟨g, mem, eq⟩

private theorem stop {xs rest : Frames} (org : ∀ f ∈ xs, f.act.1 = f.origin)
    (tags : ∀ f ∈ xs, Tagged m.members f) (nd : (actsOf xs).Nodup)
    (chain : Chain c xs) (edge : Edge owner d (actsOf xs))
    (tracks : ReadsFor a owner) (same : d.1 = owner.1) (pos : d.2 ≠ 0) (pre : y <+: d.1)
    (pass : (((xs ++ rest).filter fun g => y.isPrefixOf g.origin).takeWhile
      (·.act != a)).all (·.point.memberRole) = true) : False := by
  induction xs with
  | nil => cases edge
  | cons f fs ih =>
    rw [actsOf, List.map_cons, List.nodup_cons] at nd
    rw [actsOf, List.map_cons] at edge
    rw [List.cons_append, List.filter_cons] at pass
    have ne : f.act ≠ a := by
      intro e
      rcases tracks with rfl | shorter
      · rcases edge.cons with ⟨_, _, eq⟩ | below
        · exact nd.1 (by rw [eq, e]; exact List.mem_cons_self)
        · exact nd.1 (by rw [e]; exact below.mem.1)
      · obtain ⟨g, mem, act⟩ := above (xs := f :: fs) edge
        have plain : g.point.memberOf = none := by
          apply Classical.byContradiction
          intro role
          exact pos (by rw [← act]; exact ((tags g mem).mp role).1)
        have pre := chain.below g mem plain
        rw [← org g mem, act, same, ← org f List.mem_cons_self, e] at pre
        obtain ⟨more, eq⟩ := pre
        rw [← eq, List.length_append] at shorter
        exact (Nat.not_lt_of_ge (Nat.le_add_right _ _)) shorter
    rcases edge.cons with ⟨rfl, tail, eq⟩ | below
    · have take := List.isPrefixOf_iff_prefix.mpr (show y <+: f.origin by
        rw [← org f List.mem_cons_self]; exact pre)
      simp only [ite_eq_left take, List.takeWhile_cons, bne_iff_ne.mpr ne, ↓reduceIte,
        List.all_cons, Bool.and_eq_true] at pass
      exact pos (((tags f List.mem_cons_self).mp (role_iff.mp pass.1)).1)
    · refine ih (fun g h => org g (List.mem_cons_of_mem _ h))
        (fun g h => tags g (List.mem_cons_of_mem _ h)) nd.2 chain.rest below ?_
      split at pass
      · simp only [List.takeWhile_cons, bne_iff_ne.mpr ne, ↓reduceIte, List.all_cons,
          Bool.and_eq_true] at pass
        exact pass.2
      · exact pass

theorem Edge.blocks (edge : Edge owner d (actsOf x.frames)) (same : d.1 = owner.1)
    (tracks : ReadsFor a owner) (pos : d.2 ≠ 0) (inside : y <+: owner.1) (shape : FrameReach.Struct m)
    (ok : Aligned m.members c m) (look : m.strand? s = some x) :
    m.beginning? y a s = none := by
  cases hit : m.beginning? y a s with
  | none => rfl
  | some b =>
    obtain ⟨h, _, row, _⟩ := beginning_iff.mp hit
    have pass := (Bool.and_eq_true_iff.mp row).2
    simp only [Machine.memberLine, Machine.frameLine, look] at pass
    have tags : ∀ f ∈ x.frames, Tagged m.members f := by
      intro f mem
      apply ok.tag (fuel := 1) (s := s)
      simp only [Machine.frameLine, look]
      exact List.mem_append_left _ mem
    obtain ⟨_, _, stack, _⟩ := ok s x look
    exact (stop (shape.org x (List.mem_of_find?_eq_some look)) tags (distinct shape look)
      stack.chain edge tracks same pos (same.symm ▸ inside) pass).elim

def Suspended (c : Started SiteCode) (E : Env → Prop) (y : StrandId) (a : ActId)
    (s : StrandId) (v : Option Kernel.Begun) : Prop :=
  ∃ X, ∃ i : Issued c E y a s v X, i.head.act = a ∧
    v = some ⟨i.head.point, i.before, s⟩ ∧
    ∃ p args ds q, i.ctl = .call p args ds q

private theorem strip {ds xs : List ActId} (edge : Edge a d (ds ++ xs)) (same : d.1 = a.1)
    (nd : (ds ++ xs).Nodup) (zero : ∀ z ∈ ds, z.2 = 0)
    (apart : ∀ z ∈ ds, ∀ u ∈ xs, z.1 ≠ u.1) : Edge a d xs := by
  induction ds with
  | nil => exact edge
  | cons z ds ih =>
    rw [List.cons_append, List.nodup_cons] at nd
    rw [List.cons_append] at edge
    rcases edge.cons with ⟨rfl, tail, eq⟩ | old
    · have mem : a ∈ ds ++ xs := by rw [eq]; exact List.mem_cons_self
      rcases List.mem_append.mp mem with h | h
      · have eq := Prod.ext same ((zero _ List.mem_cons_self).trans (zero _ (List.mem_cons_of_mem _ h)).symm)
        exact (nd.1 (eq.symm ▸ mem)).elim
      · exact (apart _ List.mem_cons_self a h same).elim
    · exact ih old nd.2 (fun t ht => zero t (List.mem_cons_of_mem _ ht))
        (fun t ht => apart t (List.mem_cons_of_mem _ ht))

theorem Edge.still (edge : Edge a d (actsOf x.frames)) (same : d.1 = a.1)
    (pos : d.2 ≠ 0) (inside : y <+: a.1) (shape : FrameReach.Struct m)
    (ok : Aligned m.members c m) (look : m.strand? s = some x) :
    m.beginning? y a s = none :=
  edge.blocks same (.inl rfl) pos inside shape ok look

def CallHeld (c : Started SiteCode) (E : Env → Prop) (y : StrandId) (a owner : ActId)
    (s : StrandId) (v : Option Kernel.Begun) : Prop :=
  ∃ X, ∃ i : Issued c E y a s v X, i.head.act = owner ∧
    ∃ p args ds q, i.ctl = .call p args ds q

theorem Trail.callHeld (history : Trail c E y a s x v) (inputs : Inputs c ty)
    (tracks : ReadsFor a owner) (inside : y <+: owner.1) (edge : Edge owner d (actsOf x.frames)) (same : d.1 = owner.1) :
    d.2 ≠ 0 ∧ CallHeld c E y a owner s v := by
  induction history generalizing d with
  | seed _ _ single =>
    obtain ⟨g, eq⟩ := single
    rw [eq, actsOf, List.map_cons, List.map_nil] at edge
    rcases edge.cons with ⟨_, _, bad⟩ | bad <;> cases bad
  | late _ turn _ _ _ ih =>
    rcases turn.frames with eq | ⟨f, fs, q, old, new⟩
    · rw [eq] at edge
      exact ih edge same
    · apply ih (d := d) _ same
      rw [old]
      rw [new] at edge
      exact edge
  | unchanged _ _ update ih =>
    obtain ⟨m, look, shape, ok, eq⟩ := update
    have h := ih edge same
    rw [edge.blocks same tracks h.1 inside shape (ok inputs) look] at eq
    rw [eq]
    exact h
  | @row st X old w _ i before prior ih =>
    have source := i.ran.frames
    rw [before] at source
    have keep : ∀ {z}, Edge owner z (i.head.act :: actsOf i.rest) → z.1 = owner.1 →
        z.2 ≠ 0 ∧ CallHeld c E y a owner s w := by
      intro z e org
      have was : Edge owner z (actsOf st.frames) := by rw [source]; exact e
      have h := ih was org
      have hit := i.updated
      have look := i.look
      rw [before] at look
      rw [was.blocks org tracks h.1 inside i.shape (i.ready inputs) look, prior] at hit
      rw [hit]
      exact h
    have move := i.change
    have nd := distinct (structural i.shape (src := .strand s) (env := i.env) i.step) i.result
    generalize actsOf X.frames = xs at move nd edge
    cases move with
    | stay => exact keep edge same
    | pop => exact keep (.deeper _ edge) same
    | transfer z org pos =>
      rcases edge.cons with ⟨rfl, tail, eq⟩ | below
      · have oldEdge : Edge owner i.head.act (i.head.act :: actsOf i.rest) := by
          rw [eq]; exact .top _
        exact ⟨pos, (keep oldEdge (org.symm.trans same)).2⟩
      · exact keep (.deeper _ below) same
    | ordered ds zero apart => exact keep (strip edge same nd zero apart) same
    | call z org pos ctl =>
      rcases edge.cons with ⟨rfl, tail, eq⟩ | below
      · exact ⟨pos, X, i, (List.cons.inj eq).1, ctl⟩
      · exact keep below same

theorem Trail.suspended (history : Trail c E y a s x v) (inputs : Inputs c ty)
    (inside : y <+: a.1) (edge : Edge a d (actsOf x.frames)) (same : d.1 = a.1) :
    d.2 ≠ 0 ∧ Suspended c E y a s v := by
  obtain ⟨pos, X, i, owner, ctl⟩ := history.callHeld inputs (.inl rfl) inside edge same
  have home := i.shape.org i.st (List.mem_of_find?_eq_some i.look) i.head
    (by rw [i.ran.frames]; exact List.mem_cons_self)
  exact ⟨pos, X, i, owner, i.self owner (by rw [← home, owner]; exact inside), ctl⟩

#print axioms Trail.callHeld
#print axioms Trail.suspended

end Kernel.CalleeRows
