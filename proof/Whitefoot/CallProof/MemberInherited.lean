module

public import Whitefoot.CallProof.CopyOrigins
public import Whitefoot.CallProof.PhysicalLaunch
public import Whitefoot.CallProof.MemberRedirect

/-! # Redirects inherited from a member's starter [PAR-4] -/

@[expose] public section


namespace Kernel.CallProof

variable {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
  {p j t : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
  {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
  {y : StrandId} {k : MemberKey}

private theorem outside_unchanged {m n : Machine SourcePt} {src : StepSource}
    (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    (present : Lineage.Present m y) (outside : ¬ y <+: src.concerns)
    {s : StrandId} {z : Strand SourcePt} (below : y <+: s) (found : n.strand? s = some z) :
    m.strand? s = some z := by
  by_cases same : n.strand? s = m.strand? s
  · exact same.symm.trans found
  have ne : s ≠ src.concerns := fun eq => outside (eq ▸ below)
  have inv := FrameStep.inv_reaches reach (FrameStep.inv_start c)
  have absent := ((FrameStep.stepAt_rel inv step).strands s ne same).1
  rcases HeldLive.stepRecords step with ⟨x, _, get, _⟩ | eq
  · have going : src ≠ .terminate := by
      rintro rfl
      exact same (ChildWrites.strand?_of (HeldLive.terminateStrands step) s)
    obtain ⟨i, child⟩ := StrandOrigins.started reach step going ne absent found
    rw [child] at below
    rcases Lineage.lastChild below with sub | self
    · exact absurd ((MemberBeside.ownerOf reach get).longest y present sub) outside
    · obtain ⟨_, here⟩ := present
      rw [child, ← self, here] at absent
      cases absent
  · exact absurd (ChildWrites.strand?_of eq s) same

open JoinProtection

private theorem first_layer (L : MemberLaunch c env ms p j st g members cells next y k)
    (run : RunTo c env ms p) {z : Strand SourcePt}
    (look : (ms (j + 1)).strand? z.id = some z) (below : y <+: z.id) :
    Inherits y cells st.redirect z.redirect := by
  obtain ⟨get, pending, mode, frames, store, evs, row⟩ := L.site
  let b : MemberSite SourcePt := ⟨ms j, st, g, members, cells, next, store, ms (j + 1)⟩
  have occ : b.Occurs c env (ms p) :=
    ⟨L.begins.begins.running.1, get, mode, pending, frames, ⟨evs, row⟩, L.choice,
      L.begins.begins.step, run.reaches L.begins.lt (Nat.le_refl _)⟩
  have fresh (w : Strand SourcePt) (old : w ∈ (ms j).strands) (sub : y <+: w.id) : False := by
    have used := (FrameStep.inv_reaches occ.1 (FrameStep.inv_start c)).ids w old
    rw [L.id] at sub
    exact Nat.not_lt_of_ge (Nat.le_add_right _ k.index) (used _ _ sub)
  obtain ⟨base, _, _, _, old, _, data⟩ := launchStep occ
  have mem : z ∈ b.start.strands := List.mem_of_find?_eq_some look
  rw [data.2.2.1] at mem
  rcases JoinWrites.setMem mem with rfl | prior
  · exact (fresh st (List.mem_of_find?_eq_some get) below).elim
  obtain ⟨_, _, _, _, ⟨i, id⟩, _, _, _, _, _, shape, _⟩ :=
    (HeldLive.launch_born b.starter.id b.frame.origin (b.before.counts b.frame.origin).sites
      b.cells b.starter.reach b.entries base 0 z prior).resolve_left
        (fun h => fresh z (old ▸ h) below)
  change z.id = g.origin ++ [i] at id
  have same := Lineage.equal below (by rw [id, L.id]; simp)
  rw [ReplayPlaces.redirectOf] at shape
  rw [shape, ← same]
  exact Inherits.first _ _ _

/-- A new independent strand can start with no redirects. Otherwise
the launch layer stays ahead of the starter's entries in lookup order. -/
theorem MemberLaunch.inherits (L : MemberLaunch c env ms p j st g members cells next y k)
    (run : RunTo c env ms p) (jt : j < t) (tp : t ≤ p)
    (z : Strand SourcePt) (look : (ms t).strand? z.id = some z) (below : y <+: z.id) :
    (∀ e ∈ z.redirect, OwnRoot y e.2.root) ∨ Inherits y cells st.redirect z.redirect := by
  induction t generalizing z with
  | zero => omega
  | succ u ih =>
    by_cases first : u = j
    · subst u
      exact .inr (first_layer L run look below)
    have ju : j < u := by omega
    have up := Nat.le_of_lt tp
    have reach := run.started up
    obtain ⟨src, step⟩ := run.2 u tp
    by_cases under : y <+: src.concerns
    · rcases HeldLive.stepRecords step with ⟨x, X, get, _, _, fol, all⟩ | same
      · have sid := Lineage.foundId get
        have prev := ih ju up x (by rw [sid]; exact get) (by rw [sid]; exact under)
        rcases all z (List.mem_of_find?_eq_some look) with was | rfl | born
        · exact ih ju up z (strand?_of_nodup (strandIds_nodup reach) was) below
        · rw [fol.same.redirect]
          exact prev
        rcases prev with own | inherited
        · left
          intro e mem
          rcases born.copies e mem with old | ⟨_, eq⟩
          · rw [ReplayPlaces.redirectOf, fol.same.redirect] at old
            exact own e old
          · rw [eq]
            exact List.isPrefixOf_iff_prefix.mpr below
        rcases born.layer with empty | ⟨_, more, _, _, shape⟩
        · exact .inl (by simp [empty])
        rw [ReplayPlaces.redirectOf, fol.same.redirect] at shape
        rw [shape]
        exact .inr (inherited.extend below more)
      · have was := List.mem_of_find?_eq_some look
        rw [same] at was
        exact ih ju up z (strand?_of_nodup (strandIds_nodup reach) was) below
    · have present := (StrandTrace.growth (run.started L.begins.lt)
        (run.reaches ju up)).present y L.child
      exact ih ju up z (outside_unchanged reach step present under below look) below


/-- A destination already in the starter's redirects has a strand
number reserved before any sibling started. -/
theorem MemberLaunch.inherited_external (L : MemberLaunch c env ms p j st g members cells next y k)
    (run : RunTo c env ms p) {e : CellPlaces × Place} (mem : e ∈ st.redirect)
    (v : StrandId) (l : MemberKey) (listed : (v, l) ∈ (ms p).members)
    (origin : l.origin = k.origin) (site : l.site = k.site) : ¬ OwnRoot v e.2.root := by
  have choice : env.overlap l.origin l.site = true := by
    rw [origin, site, L.origin, L.count]
    exact L.choice
  obtain ⟨j', st', g', _, _, _, V⟩ := member_launched_of_choice run listed (.inr choice)
  obtain ⟨rfl, rfl, rfl⟩ := launched_together run V L origin site
  have reach := L.begins.begins.running.1
  have here := List.mem_of_find?_eq_some L.site.1
  obtain ⟨w, i, below, eq⟩ := (copy_origins reach _ here).roots e mem
  have used := ((FrameStep.inv_reaches reach (FrameStep.inv_start c)).ids _ here).above below
  rw [eq]
  intro own
  have sub : v <+: w := List.isPrefixOf_iff_prefix.mp own
  rw [V.id] at sub
  exact Nat.not_lt_of_ge (Nat.le_add_right _ l.index) (used _ _ sub)

/-- An active cell would have intercepted this descendant before
lookup reached the inherited suffix. Inactive indices impose no test. -/
theorem MemberLaunch.missed_key {T Q : Type} [DecidableEq T]
    {view : LaunchReading SourcePt Q T}
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (names : CellsAtLaunch c env view) (clear : ¬ Race (ms j).trace)
    {d : Place} (miss : ∀ cell ∈ cells, cell.places.covers d ≠ true)
    {key : Q} {x : Place} (sel : launchDenotes view (ms j) g k.index key x)
    (cov : x.covers d = true) :
    Physical.Ordinary (view.views g.point) (cellCount c g.point) k.index key := by
  rw [cellCount_at L.site]
  intro u mem place i use
  apply Nat.le_of_not_lt
  intro hi
  have at_ := List.getElem?_eq_getElem hi
  have eq := names _ L.begins.begins.running.1 clear _ _ _ _ _ L.site L.choice
    i _ at_ _ u mem use key place x sel
  have inside := List.mem_of_getElem? at_
  apply miss _ inside
  have one := (L.binding_cell inside).2
  exact (CellPlaces.covers_iff _ _).mpr ⟨x, [], by
    simp [CellPlaces.Part, Cell.places, one, eq], cov⟩

end Kernel.CallProof
