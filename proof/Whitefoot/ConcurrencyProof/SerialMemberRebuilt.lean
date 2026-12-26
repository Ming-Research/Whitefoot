import Whitefoot.ConcurrencyProof.SerialMemberRuns

/-!
# The sites after a step of the running member

`memberLevelRebuilt`: where the starter's store lies beside that of the run
`LevelSite.varied` after a step of the running member (`MemberSite.Beside`),
the two machines are related again, with the runs' new machines at the
member's site.

A place is compared by what it is in. A place under a cell holds what the copy
holds (`filled_cell`), and a binding of the member what the run holds. A place
under a write of the step holds what the run's step left there, above and
below, and a place no write covers shows what it did before the step
(`Stepped.level_observe`). The other open sites are of other contexts, so the
step leaves them as they were (`Stepped.other`).

The run may do the cleanup of an object after its step, which empties no
binding (`kept_bindings`).
-/

namespace Kernel.SerialMemberRebuilt

open SerialSites SerialMember SerialMemberStart SerialMemberPlaces SerialMemberTwin SerialMemberRuns

/-! ## Stores compared by what their places show -/

section store
variable {s t : Store} {p q : Place} {r : Root}

theorem observe_under (same : PlaceAgrees s t q) (cover : q.covers p = true) : s.observe p = t.observe p := by
  obtain ⟨r, l⟩ := p
  obtain ⟨er, d, hd⟩ := ov_covers_iff.mp cover
  dsimp only at er hd
  subst er hd
  exact PlaceFrame.agrees_observe (SerialBeside.agrees_of_projects
    (SerialBeside.projects_below (SerialBeside.projects_of_agrees same) d))

/-- Two stores that show the same at each place of a root hold the same
there. -/
theorem root_of_observe (same : ∀ p : Place, p.root = r → s.observe p = t.observe p) :
    s.root? r = t.root? r := by
  have agree := PlaceFrame.observe_agrees s t ⟨r, []⟩ fun q cover => same q (ov_covers_iff.mp cover).1
  have top := agree.2 _ (ov_covers_refl _)
  rwa [Store.get?_root, Store.get?_root] at top

theorem root_none (same : s.observe ⟨r, []⟩ = t.observe ⟨r, []⟩) (none_ : t.root? r = none) :
    s.root? r = none := by
  have shape : (s.get? ⟨r, []⟩).map Held.shape = (t.get? ⟨r, []⟩).map Held.shape := congrArg Prod.snd same
  rw [Store.get?_root, Store.get?_root, none_] at shape
  cases found : s.root? r with
  | none => rfl
  | some v =>
    rw [found] at shape
    cases shape

/-- What a map's entry holds is a value of an entry. -/
theorem entry_packs {w : Owned} (get : s.get? p = some (.owned w)) (entry : s.selectsEntry p = true) :
    ∃ e, Sparse.pack (some w) = some e := by
  obtain ⟨r, path⟩ := p
  rcases rel_nil_or_snoc path with h | ⟨q, i, h⟩
  · subst path
    simp [Store.selectsEntry] at entry
  · subst path
    simp only [Store.selectsEntry, (rel_snoc_last q i).2, Bool.and_eq_true] at entry
    obtain ⟨entries, parent⟩ : ∃ e, s.get? ⟨r, q⟩ = some (.owned (.keyed e)) := by
      have keyed := entry.2
      unfold keyedRead at keyed
      split at keyed
      · exact ⟨_, by assumption⟩
      · contradiction
    obtain ⟨old, root, above⟩ := rel_get?_owned parent
    obtain ⟨old', root', here⟩ := rel_get?_owned get
    obtain rfl : old = old' := by simpa using root.symm.trans root'
    rw [PlaceFrame.at?_append, above] at here
    have read : entries.get i = some w := by
      have part : (Owned.keyed entries).at? [i] = some w := here
      simp only [Owned.at?] at part
      split at part
      · rename_i w' eq
        rw [eq, part]
      · cases part
    unfold Sparse.get at read
    cases found : entries.find? i with
    | none =>
      rw [found] at read
      obtain rfl := Option.some.inj read
      exact ⟨_, rfl⟩
    | some ps =>
      rw [found] at read
      cases ps with
      | nil => simp [Sparse.unpack] at read
      | vacant rest =>
        obtain rfl := Option.some.inj read
        exact ⟨_, rfl⟩
      | full u rest =>
        obtain rfl := Option.some.inj read
        exact ⟨_, rfl⟩

/-- What one store holds at a place can be put there in another, where the
place exists and both tell alike whether it is a map's entry. -/
theorem put_held (live : s.placeExists p = true) (entry : s.selectsEntry p = t.selectsEntry p) :
    (s.put p (t.get? p)).isSome = true := by
  obtain ⟨r, l⟩ := p
  cases l with
  | nil =>
    rw [Store.put_root]
    rfl
  | cons i l =>
    obtain ⟨y, get⟩ : ∃ y : Option Owned, t.get? ⟨r, i :: l⟩ = y.map Held.owned := by
      cases root : t.root? r with
      | none => exact ⟨none, by simp [Store.get?, root]⟩
      | some hd =>
        cases hd with
        | owned v => exact ⟨v.at? (i :: l), by simp [Store.get?, root]⟩
        | _ => exact ⟨none, by simp [Store.get?, root]⟩
    rw [get]
    obtain ⟨_, put⟩ := StorePut.putDefined (x := y) live fun w here sel => by
      rw [here] at get
      exact entry_packs get (entry.symm.trans sel)
    rw [put]
    rfl

end store

section
variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {T : Place → Owned → Prop} {L : Nat}
  {m n m' n' : Machine P} {os : List (LevelSite P)} {o : LevelSite P} {x x' st : Strand P}
  {later : List (Strand P)} {k k' : MemberKey} {a₁ v₁ a v q q' : Machine P} {log : List Access}

/-- The run `varied` keeps its bindings through the cleanup it does after the
member's step. -/
theorem kept_bindings (h : Runner c env J T L n os o x st k) (first : (o.split n).2 = x :: later)
    (B : SerialMemberRuns.Beside c (env.below (L + 1)) o x x' k n n' a₁ v₁ a v) : Keeps v₁.store v.store := by
  obtain ⟨_, _, _, _, legal, _, _, alone, _⟩ := h.site.running x later first
  obtain ⟨_, _, mf⟩ := SerialMemberStart.facts h
  have occ := h.site.launch
  obtain ⟨moveA, moveV⟩ := one_on B.goes
  obtain ⟨w, path, tw, keep⟩ := cleaned_along mf h.stage.live (mf.sites o.site occ).2 occ h.starts legal
    B.goes.cleaned.1 (h.position.alone.trans moveA) v₁ B.once (alone.trans moveV)
    (copied_inv occ (alone.trans moveV))
  obtain rfl : v = w := rests_once B.goes.cleaned.2 (fun owes => B.goes.rested (owing_same B.twin.symm owes)) path
    fun owes => B.goes.rested (owing_same tw.symm owes)
  exact keep

/-! ## What the reductions and the filled cells leave -/

theorem varied_bound (h : Runner c env J T L n os o x st k) (first : (o.split n).2 = x :: later) :
    FrameStep.Bound o.varied.store := by
  obtain ⟨_, _, _, _, legal, _, _, alone, _⟩ := h.site.running x later first
  exact (inv_along alone (copies_inv h.site.launch h.starts legal)).bound

/-- A place no cell covers shows what it does in the machine, where its binding
is not the first activation of a member that completed. -/
theorem filled_observe (h : Runner c env J T L n os o x st k) (red : o.reduced n = some q) {p : Place}
    (cells : ∀ cl ∈ o.site.cells, (o.site.starter.reached cl.cell).covers p = false)
    (gone : ∀ act ∈ ended o n, ∀ name, p.root ≠ .binding act name) :
    (filled o x q.store).observe p = n.store.observe p := by
  have fill : (filled o x q.store).observe p = q.store.observe p :=
    fold_observe (to := fun c : Nat × Cell => o.site.starter.reached c.2.cell)
      (v := fun c : Nat × Cell => o.varied.store.get? (copyPlace (x.id, 0) c.1)) _ q.store fun c hc => by
        obtain ⟨j, hj, eq⟩ := ReplayPlaces.mem_numbered.mp hc
        rw [eq]
        exact cells _ (List.getElem_mem hj)
  obtain ⟨st', q', look, joined, rfl⟩ := reduced_some.mp red
  cases Option.some.inj (h.known.look.symm.trans look)
  refine fill.trans ((PlaceFrame.agrees_observe (dropped_agrees q' gone).1).symm.trans ?_)
  refine SerialJoins.kept_cells joined fun cl hc => ?_
  rw [h.known.redirect]
  exact cells cl hc

/-- A binding of the member that is none of its activations' holds nothing. -/
theorem gone_root (h : Runner c env J T L n os o x st k) (red : o.reduced n = some q) {act : ActId}
    (own : x.id <+: act.1) (off : act ∉ x.activations) (name : String) :
    (filled o x q.store).root? (.binding act name) = none := by
  refine root_none (filled_observe h red (fun cl hc => ?_) fun act' ended_ name' eq => ?_) ?_
  · cases hit : (o.site.starter.reached cl.cell).covers ⟨.binding act name, []⟩ with
    | false => rfl
    | true => exact absurd own (cell_off h hc (ov_covers_iff.mp hit).1.symm h.listed)
  · obtain ⟨rfl, _⟩ := Root.binding.inj eq
    exact not_ended h own ended_
  · cases found : n.store.root? (.binding act name) with
    | none => rfl
    | some _ =>
      exact absurd (held_own h ((FrameStep.inv_reaches h.stage.reach (FrameStep.inv_start c)).bound act name
        (by rw [found]; rfl)) own) off

/-- The first activation of a member that completed is gone after the
reductions. -/
theorem ended_root (h : Runner c env J T L n os o x st k) (red : o.reduced n = some q) {act : ActId}
    (over : act ∈ ended o n) (name : String) : (filled o x q.store).root? (.binding act name) = none := by
  have fill : (filled o x q.store).root? (.binding act name) = q.store.root? (.binding act name) :=
    fold_other (fun _ c hc => putAt_other _ _ fun root => by
      obtain ⟨j, hj, eq⟩ := ReplayPlaces.mem_numbered.mp hc
      obtain ⟨z, hz, rfl⟩ := ended_mem over
      rw [eq] at root
      exact cell_off h (List.getElem_mem hj) root.symm hz (Lineage.self _)) q.store
  obtain ⟨_, _, _, _, rfl⟩ := reduced_some.mp red
  rw [fill]
  exact SerialJoins.dropped_gone over

/-! ## The step -/

/-- A step of the running member above, and the store it leaves below, as
`MemberLevelRebuilt` takes them. The member may have completed. -/
structure Moved (c : C) (env : Env) (J : Judges Q) (T : Place → Owned → Prop) (L : Nat)
    (m n m' n' : Machine P) (os : List (LevelSite P)) (o : LevelSite P) (x x' st : Strand P)
    (later : List (Strand P)) (k : MemberKey) (a₁ v₁ a v : Machine P) (log : List Access) : Prop where
  run : Runner c env J T L n os o x st k
  between : Between c env J T L m n n os
  mem : o ∈ os
  first : (o.split n).2 = x :: later
  step : stepBy c (env.below (L + 1)) n x.id = some n'
  now : n'.strand? x.id = some x'
  runs : SerialMemberRuns.Beside c (env.below (L + 1)) o x x' k n n' a₁ v₁ a v
  logs : ∀ y, y ∈ log ↔ ∃ e ∈ stepEvents o.varied v₁, e.kind = .access y
  beside : o.site.Beside x.id m.store (fun act => act ∈ x.activations ∨ act ∈ x'.activations) log (n.Frees x)
    m'.store v₁.store
  freed : ∀ r, n.Frees x r → m'.store.root? r = n'.store.root? r ∧ ∀ p ∈ os, ¬ p.region r

/-- Such a step that leaves the member not completed. -/
structure Stepped (c : C) (env : Env) (J : Judges Q) (T : Place → Owned → Prop) (L : Nat)
    (m n m' n' : Machine P) (os : List (LevelSite P)) (o : LevelSite P) (x x' st : Strand P)
    (later : List (Strand P)) (k : MemberKey) (a₁ v₁ a v : Machine P) (log : List Access) : Prop
    extends Moved c env J T L m n m' n' os o x x' st later k a₁ v₁ a v log where
  active : x'.completed = false

namespace Moved
variable (S : Moved c env J T L m n m' n' os o x x' st later k a₁ v₁ a v log)
include S

theorem step' : stepAt c (env.below (L + 1)) n (.strand x.id) = some n' := S.step

theorem reach' : Reaches c (env.below (L + 1)) (Machine.start c) n' := S.run.stage.reach.tail S.step'

theorem live' : n'.ended = none := stays_live S.run S.step

theorem state' : Lineage.State c (env.below (L + 1)) n' n' := S.run.stage.all.state S.reach' S.live'

theorem id' : x'.id = x.id := S.runs.position.id

theorem mode' : x'.mode = .run ∧ x'.member = true := by
  obtain ⟨_, _, control, _⟩ := S.runs.position.control
  exact ⟨control.2.2.2.2.2.1, control.2.2.2.2.2.2.2.2.1⟩

/-- The activations the step's stores are compared at are the member's. -/
theorem acts_own {act : ActId} (h : act ∈ x.activations ∨ act ∈ x'.activations) : x.id <+: act.1 := by
  rcases h with old | new
  · exact S.run.known.own _ S.run.listed _ S.run.look act old
  · have under := activations_under (S.state'.get S.now) act new
    rwa [S.id'] at under

theorem events : stepEvents o.varied v₁ = stepEvents o.actual a₁ := by
  unfold stepEvents
  rw [S.run.twin.trace, S.runs.once.trace]

theorem event {y : Access} (h : y ∈ log) : ∃ e ∈ stepEvents o.actual a₁, e.kind = .access y := by
  obtain ⟨e, he, kind⟩ := (S.logs y).mp h
  rw [S.events] at he
  exact ⟨e, he, kind⟩

/-- An access of the step was made by a step of the run from the launch. -/
theorem matched {e : Event} (he : e ∈ stepEvents o.actual a₁) :
    MemberTakes.Matches c (env.below (L + 1)) x.id n n' o.actual a₁ := by
  rcases S.runs.matched with ⟨_, eq⟩ | ⟨_, matched⟩
  · rw [eq, stepEvents, List.drop_eq_nil_of_le (by simp)] at he
    cases he
  · exact matched

theorem places {y : Access} (h : y ∈ log) :
    ReplayKeep.OnSite o.site x.id y.place ∧
      ∀ act name, y.place.root = .binding act name → ¬ x.id <+: act.1 → ∀ z ∈ o.ids, ¬ z <+: act.1 := by
  obtain ⟨e, he, kind⟩ := S.event h
  obtain ⟨site, _, apart⟩ := logged S.run S.first S.runs.matched he kind
  exact ⟨site, apart⟩

/-- An access that covers a place no cell covers is under no copy. -/
theorem plain {y : Access} (h : y ∈ log) {p : Place} (cover : (o.site.onStack x.id y.place).covers p = true)
    (cells : ∀ cl ∈ o.site.cells, (o.site.starter.reached cl.cell).covers p = false) :
    o.site.onStack x.id y.place = y.place := by
  rcases ReplayKeep.placeCases (S.places h).1 with ⟨i, cl, hi, _, stack⟩ | ⟨_, stack⟩
  · rw [stack] at cover
    have hit := ov_covers_trans (ReplayKeep.covers_under (o.site.starter.reached cl.cell) y.place.path) cover
    rw [cells cl (List.mem_of_getElem? hi)] at hit
    cases hit
  · exact stack

/-- A place that showed the same above and below before the step does after it,
off the member's bindings, the cells and the root of a cleaned object. -/
theorem level_observe {p : Place} (own : ∀ act name, p.root = .binding act name → ¬ x.id <+: act.1)
    (free : ¬ n.Frees x p.root) (cells : ∀ cl ∈ o.site.cells, (o.site.starter.reached cl.cell).covers p = false)
    (was : m.store.observe p = n.store.observe p) : m'.store.observe p = n'.store.observe p := by
  by_cases hit : ∃ y ∈ log, y.writes = true ∧ (o.site.onStack x.id y.place).covers p = true
  · obtain ⟨y, hy, _, cover⟩ := hit
    have stack := S.plain hy cover cells
    have accessed := S.beside.accessed y hy
    rw [stack] at accessed cover
    have root : p.root = y.place.root := (ov_covers_iff.mp cover).1
    obtain ⟨e, he, kind⟩ := S.event hy
    have left : PlaceAgrees n'.store a₁.store y.place := (S.matched he).2.2.1 e he y kind
    have runs : PlaceAgrees v₁.store a₁.store y.place := by
      refine ReplayEdits.agrees_of_root ?_ (exists_like fun act name _ => by rw [S.runs.once.acts])
      exact S.runs.once.reads ⟨y.place.root, []⟩ fun act name eq => own act name (root.trans eq)
    exact observe_under (StorePut.agrees_trans (SerialBeside.agrees_of_projects accessed)
      (StorePut.agrees_trans runs (StorePut.agrees_symm left))) cover
  · have kept : m'.store.observe p = m.store.observe p := by
      refine S.beside.kept p (fun act name eq h => own act name eq (S.acts_own h)) free fun y hy writes => ?_
      cases cover : (o.site.onStack x.id y.place).covers p with
      | false => rfl
      | true => exact absurd ⟨y, hy, writes, cover⟩ hit
    refine kept.trans (was.trans (observes S.run S.step S.runs.matched
      (fun act name eq => outer_acts S.run S.step (own act name eq)) free fun e he y kind writes => ?_))
    have hy : y ∈ log := (S.logs y).mpr ⟨e, by rw [S.events]; exact he, kind⟩
    cases cover : y.place.covers p with
    | false => rfl
    | true =>
      exfalso
      rcases ReplayKeep.placeCases (S.places hy).1 with ⟨i, _, _, copy, _⟩ | ⟨_, stack⟩
      · have root : p.root = y.place.root := (ov_covers_iff.mp cover).1
        exact own (x.id, 0) (copyName i) (root.trans (congrArg Place.root copy)) (Lineage.self _)
      · exact hit ⟨y, hy, writes, by rw [stack]; exact cover⟩

/-- No binding is freed by an object's cleanup. -/
theorem binding_kept {p : Place} {act : ActId} {name : String} (root : p.root = .binding act name) :
    ¬ n.Frees x p.root :=
  fun freed => (freed_apart S.run freed).1 act name root

theorem sibling_off {z : StrandId} (hz : z ∈ o.ids) (ne : z ≠ x.id) : ¬ x.id <+: z := by
  intro pre
  obtain ⟨i, e⟩ := S.run.waiter.members _ hz
  obtain ⟨j, e'⟩ := S.run.waiter.members _ S.run.listed
  exact ne (Lineage.equal pre (by rw [e, e']; simp)).symm

/-- The step leaves the first activations of the other members as they were
below. -/
theorem sibling_root {z : StrandId} (hz : z ∈ o.ids) (ne : z ≠ x.id) (name : String) :
    m'.store.root? (.binding (z, 0) name) = m.store.root? (.binding (z, 0) name) := by
  refine root_of_observe fun p hp => S.beside.kept p (fun act name' eq h => ?_) (S.binding_kept hp) fun y hy _ => ?_
  · obtain ⟨rfl, _⟩ := Root.binding.inj (hp.symm.trans eq)
    exact S.sibling_off hz ne (S.acts_own h)
  · cases cover : (o.site.onStack x.id y.place).covers p with
    | false => rfl
    | true =>
      exfalso
      have root := (ov_covers_iff.mp cover).1.symm.trans hp
      rcases ReplayKeep.placeCases (S.places hy).1 with ⟨i, cl, hi, _, stack⟩ | ⟨_, stack⟩ <;> rw [stack] at root
      · exact cell_off S.run (List.mem_of_getElem? hi) root hz (Lineage.self _)
      · exact (S.places hy).2 _ _ root (S.sibling_off hz ne) z hz (Lineage.self _)

/-! ## Strands and members -/

/-- The step starts no strand. -/
theorem old {s : StrandId} {t : Strand P} (look : n'.strand? s = some t) (ne : s ≠ x.id) :
    n.strand? s = some t := by
  rcases StrandOrigins.moved (src := .strand x.id)
    (FrameStep.inv_reaches S.run.stage.reach (FrameStep.inv_start c)) (StrandOrigins.everyone S.run.stage.reach)
    S.step' with eq | ⟨_, _, _, mv⟩
  · cases eq
  · rcases mv.others s t ne look with old | ⟨_, j, _, eq⟩
    · exact old
    · exfalso
      obtain ⟨i, edge⟩ := S.run.waiter.members _ S.run.listed
      have eq : s = n.originOf x.id ++ [j] := eq
      have origin : n.originOf x.id = x.origin := by simp [Machine.originOf, S.run.look]
      have own : x.id <+: s := by
        rw [eq, origin]
        exact Lineage.chain ((state S.run).get S.run.look).owner.under ⟨[j], rfl⟩
      exact ne ((none_under (x := x') S.run.stage.all S.reach' S.live' (S.id'.trans edge) S.run.waiter.level
        (by rw [S.id']; exact S.now) S.mode'.2 ⟨t, look⟩ (by rw [S.id']; exact own)).trans S.id')

theorem strand_same {s : StrandId} (ne : s ≠ x.id) : n'.strand? s = n.strand? s := by
  cases found : n.strand? s with
  | some w => exact record_kept S.run.stage.reach S.step' found ne
  | none =>
    cases found' : n'.strand? s with
    | none => rfl
    | some t =>
      rw [S.old found' ne] at found
      cases found

theorem taken_same {s : StrandId} {key : MemberKey} : Lineage.Taken n' s key ↔ Lineage.Taken n s key := by
  constructor
  · rintro ⟨mem, taken⟩
    refine ⟨Classical.byContradiction fun new => ?_, taken⟩
    obtain ⟨t, look, _⟩ := Birth.bornFrame (src := .strand x.id) S.run.stage.reach S.step' mem new taken
    have absent := Birth.bornAbsent (src := .strand x.id) S.run.stage.reach S.step' mem new taken
    by_cases here : s = x.id
    · rw [here, S.run.look] at absent
      cases absent
    · rw [S.old look here] at absent
      cases absent
  · rintro ⟨mem, taken⟩
    exact ⟨members_kept S.run.stage.reach (.step _ _ _ _ S.step' (.refl _)) _ mem, taken⟩

theorem level_same (s : StrandId) : n'.levelMember L s = n.levelMember L s := by
  refine Bool.eq_iff_iff.mpr ?_
  rw [level_member, level_member]
  exact ⟨fun ⟨key, taken, level⟩ => ⟨key, S.taken_same.mp taken, level⟩,
    fun ⟨key, taken, level⟩ => ⟨key, S.taken_same.mpr taken, level⟩⟩

/-! ## The other open sites -/

/-- Another open site stays as it was: the member is of another context than
its starter, and writes nothing in its region, above or below. -/
theorem other {p : LevelSite P} (hp : p ∈ os) (ne : p.site.starter.id ≠ o.site.starter.id) :
    (p.OpenAt c env T L n' ∧ p.SameAt n n') ∧
      (∀ r, p.region r → m'.store.root? r = m.store.root? r) ∧
      ∀ act, p.actRegion act → (act ∈ m'.store.acts ↔ act ∈ m.store.acts) := by
  have all := S.run.stage.all
  have reach := S.run.stage.reach
  have live := S.run.stage.live
  obtain ⟨w, wp, _⟩ := S.run.stage.waiter hp
  have ord := all.ordinary reach live
  obtain ⟨z, _, ctx, apart⟩ := contexts_apart all S.between.path live S.run.waiter wp
    (fun e => ne (by rw [← S.run.waiter.id, ← wp.id, e]))
  obtain ⟨regions, actRegions⟩ := regions_apart all reach live S.run.waiter wp ctx apart
  have sep : ¬ Ordinary.Same n w.id x.id := fun alike =>
    apart ((S.run.waiter.side (state S.run) ord ctx (a := (x.id, 0))
      (.inl ⟨x.id, S.run.listed, Lineage.self _⟩)).trans (alike z ctx).symm)
  have mine : o.actRegion (x.id, 0) := .inl ⟨x.id, S.run.listed, Lineage.self _⟩
  have at' := S.run.stage.sites.sites p hp
  have notStarter : x.id ≠ p.site.starter.id := by
    intro eq
    have no := wp.no_member (state S.run)
    rw [wp.id, ← eq, level_member.mpr ⟨k, S.run.taken, S.run.level⟩] at no
    cases no
  have kept := apart_keeps all reach at'.isOpen wp (src := .strand x.id) (fun h => by cases h) S.step' sep
    notStarter fun s hs eq => actRegions _ mine (.inl ⟨s, hs, by rw [eq]; exact Lineage.self _⟩)
  refine ⟨⟨⟨at'.level, kept.1⟩, kept.2⟩, fun r hr => ?_, fun act ha => S.beside.others act fun h =>
    actRegions act (.inl ⟨x.id, S.run.listed, S.acts_own h⟩) ha⟩
  refine root_of_observe fun d hd => S.beside.kept d (fun act name eq h => ?_)
    (fun freed => (S.freed _ freed).2 p hp (by rw [hd]; exact hr)) fun y hy writes => ?_
  · refine regions r ?_ hr
    rw [← hd, eq]
    exact region_member S.run.listed (S.acts_own h) name
  · cases cover : (o.site.onStack x.id y.place).covers d with
    | false => rfl
    | true =>
      exfalso
      have root := (ov_covers_iff.mp cover).1.symm.trans hd
      rcases ReplayKeep.placeCases (S.places hy).1 with ⟨i, cl, hi, _, stack⟩ | ⟨_, stack⟩ <;> rw [stack] at root
      · exact regions r (region_targets ⟨cl, List.mem_of_getElem? hi, root⟩) hr
      · obtain ⟨e, he, kind⟩ := S.event hy
        obtain ⟨e', he', y', kind', place, writes'⟩ := (S.matched he).2.2.2 e he y kind
        refine (wp.covers all reach live).writes all reach S.step' live S.live' sep he' kind' (writes' writes) ?_
        rw [place, root]
        exact hr

/-! ## The site stays open -/

/-- No cell covers the record a cell is a part of. -/
theorem parent_free {i : Nat} {cl : Cell} (hi : o.site.cells[i]? = some cl)
    (part : (o.site.starter.reached cl.cell).path ≠ []) : ∀ cl' ∈ o.site.cells,
      (o.site.starter.reached cl'.cell).covers
        ⟨(o.site.starter.reached cl.cell).root, (o.site.starter.reached cl.cell).path.dropLast⟩ = false := by
  intro cl' hc
  cases cover : (o.site.starter.reached cl'.cell).covers
      ⟨(o.site.starter.reached cl.cell).root, (o.site.starter.reached cl.cell).path.dropLast⟩ with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hc
    by_cases same : j = i
    · subst same
      obtain rfl : cl = cl' := Option.some.inj (hi.symm.trans hj)
      obtain ⟨_, d, eq⟩ := ov_covers_iff.mp cover
      have len := congrArg List.length eq
      have pos := List.length_pos_iff.mpr part
      simp only [List.length_append, List.length_dropLast] at len
      omega
    · have apart := ReplayKeep.targetsApart (near S.run).apart hj hi same
      rw [ReplayKeep.overlaps_of_covers (ov_covers_trans cover (StorePut.parentCovers _))] at apart
      cases apart

/-- A cell is a map's entry below after the step where the reductions before it
leave it one. -/
theorem entry_same (red : o.reduced n = some q) {i : Nat} {cl : Cell} (hi : o.site.cells[i]? = some cl) :
    q.store.selectsEntry (o.site.starter.reached cl.cell) =
      m'.store.selectsEntry (o.site.starter.reached cl.cell) := by
  have hc := List.mem_of_getElem? hi
  obtain ⟨p, red', roots, acts⟩ := lowered S.between S.mem S.first
  obtain rfl : q = p := Option.some.inj (red.symm.trans red')
  by_cases part : (o.site.starter.reached cl.cell).path = []
  · unfold Store.selectsEntry
    rw [part]
    rfl
  · have free := S.parent_free hi part
    obtain ⟨notCopy, notOwn⟩ := not_copy S.run hc
    obtain ⟨root, there⟩ := lowered_root roots acts (region_targets ⟨cl, hc, rfl⟩) notCopy notOwn
    refine StorePut.selectsEntry_of_observe ?_
    have fill : (filled o x q.store).observe
          ⟨(o.site.starter.reached cl.cell).root, (o.site.starter.reached cl.cell).path.dropLast⟩ =
        q.store.observe
          ⟨(o.site.starter.reached cl.cell).root, (o.site.starter.reached cl.cell).path.dropLast⟩ :=
      fold_observe (to := fun c : Nat × Cell => o.site.starter.reached c.2.cell)
        (v := fun c : Nat × Cell => o.varied.store.get? (copyPlace (x.id, 0) c.1)) _ q.store fun c hc => by
          obtain ⟨j, hj, eq⟩ := ReplayPlaces.mem_numbered.mp hc
          rw [eq]
          exact free _ (List.getElem_mem hj)
    have below : m.store.observe
          ⟨(o.site.starter.reached cl.cell).root, (o.site.starter.reached cl.cell).path.dropLast⟩ =
        (filled o x q.store).observe
          ⟨(o.site.starter.reached cl.cell).root, (o.site.starter.reached cl.cell).path.dropLast⟩ :=
      ReplayEdits.observe_of_root root there
    refine fill.symm.trans (below.symm.trans (Eq.symm ?_))
    refine S.beside.kept _ (fun act name eq h => cell_off S.run hc eq S.run.listed (S.acts_own h))
      (fun freed => (freed_apart S.run freed).2 o S.mem cl hc rfl) fun y hy _ => ?_
    cases cover : (o.site.onStack x.id y.place).covers
        ⟨(o.site.starter.reached cl.cell).root, (o.site.starter.reached cl.cell).path.dropLast⟩ with
    | false => rfl
    | true =>
      exfalso
      rw [S.plain hy cover free] at cover
      have apart := (S.places hy).1.apart hc
      rw [ReplayKeep.overlaps_of_covers (ov_covers_trans cover (StorePut.parentCovers _))] at apart
      cases apart

/-- The starter waits on. -/
theorem starter' : n'.strand? o.site.starter.id = some st :=
  record_kept S.run.stage.reach S.step' S.run.known.look (starter_other S.run)

end Moved

/-- What the copies hold in the run after the step can be put into the cells:
below, the cells hold it. -/
theorem Stepped.fits (S : Stepped c env J T L m n m' n' os o x x' st later k a₁ v₁ a v log) :
    ∀ r, o.reduced n' = some r → ∀ i cl, o.site.cells[i]? = some cl →
      (r.store.put (o.site.starter.reached cl.cell) (v.store.get? (copyPlace (x.id, 0) i))).isSome = true := by
  intro r red' i cl hi
  have hc := List.mem_of_getElem? hi
  obtain ⟨q, red, _⟩ := lowered S.between S.mem S.first
  obtain ⟨r', red'', same⟩ := reduced_after S.run S.mem S.first S.step S.runs.matched S.now S.active red
  obtain rfl : r = r' := Option.some.inj (red'.symm.trans red'')
  obtain ⟨_, _, _, q', _, redQ, _, _, _, _, puts⟩ := S.run.site.running x later S.first
  obtain rfl : q = q' := Option.some.inj (red.symm.trans redQ)
  obtain ⟨_, put⟩ := Option.isSome_iff_exists.mp (puts i cl hi)
  have live : r.store.placeExists (o.site.starter.reached cl.cell) = true :=
    (same cl hc).1.1.symm.trans (exists_of_put (cell_root S.run red hc) put)
  have held : v.store.get? (copyPlace (x.id, 0) i) = m'.store.get? (o.site.starter.reached cl.cell) :=
    ((kept_bindings S.run S.first S.runs).roots (x.id, 0) (copyName i)).trans
      (ReplayRows.projects_iff.mp (S.beside.cells i cl hi)).2.symm
  rw [held]
  exact put_held live ((same cl hc).2.symm.trans (S.entry_same red hi))

/-! ## The sites with the runs' new machines -/

/-- The site with the runs' new machines. -/
abbrev went (o : LevelSite P) (a v : Machine P) : LevelSite P := { o with actual := a, varied := v }

/-- The open sites with it in the place of the old. -/
def wentAll (os : List (LevelSite P)) (o : LevelSite P) (a v : Machine P) : List (LevelSite P) :=
  os.map fun p => if p.site.starter.id = o.site.starter.id then { o with actual := a, varied := v } else p

theorem went_mem (mem : o ∈ os) : went o a v ∈ wentAll os o a v :=
  List.mem_map.mpr ⟨o, mem, ite_eq_left rfl⟩

theorem went_old {p : LevelSite P} (hp : p ∈ os) (ne : p.site.starter.id ≠ o.site.starter.id) :
    p ∈ wentAll os o a v :=
  List.mem_map.mpr ⟨p, hp, ite_eq_right ne⟩

theorem went_cases {p : LevelSite P} (hp : p ∈ wentAll os o a v) :
    p = went o a v ∨ p ∈ os ∧ p.site.starter.id ≠ o.site.starter.id := by
  obtain ⟨p', hp', eq⟩ := List.mem_map.mp hp
  by_cases same : p'.site.starter.id = o.site.starter.id
  · rw [ite_eq_left same] at eq
    exact .inl eq.symm
  · rw [ite_eq_right same] at eq
    subst eq
    exact .inr ⟨hp', same⟩

namespace Moved
variable (S : Moved c env J T L m n m' n' os o x x' st later k a₁ v₁ a v log)
include S

/-- What holds of the new sites holds of the old, where it is of what the runs
do not change. -/
theorem went_all {b w : Machine P} {M : LevelSite P → Prop} (all : ∀ p ∈ wentAll os o b w, M p)
    (same : M (went o b w) → M o) : ∀ p ∈ os, M p := by
  intro p hp
  by_cases eq : p.site.starter.id = o.site.starter.id
  · rw [nodup_inj S.run.stage.sites.distinct p hp o S.mem eq]
    exact same (all _ (went_mem S.mem))
  · exact all p (went_old hp eq)

/-- The open sites after the step, where the member's with new machines is open. -/
theorem sites_open {b w : Machine P} (here : (went o b w).OpenAt c env T L n') :
    n'.LevelSites c env T L (wentAll os o b w) := by
  refine ⟨?_, fun p hp => ?_, fun t mem z level joins => ?_⟩
  · have same : (wentAll os o b w).map (·.site.starter.id) = os.map (·.site.starter.id) := by
      unfold wentAll
      rw [List.map_map]
      refine List.map_congr_left fun p _ => ?_
      by_cases eq : p.site.starter.id = o.site.starter.id
      · simp only [Function.comp_apply, ite_eq_left eq]
        exact eq.symm
      · simp only [Function.comp_apply, ite_eq_right eq]
    rw [same]
    exact S.run.stage.sites.distinct
  · rcases went_cases hp with rfl | ⟨old, ne⟩
    · exact here
    · exact (S.other old ne).1.1
  · have look := (S.run.stage.all.ordinary S.reach' S.live').index.lookup t mem
    have ne : t.id ≠ x.id := by
      intro eq
      rw [eq, S.now] at look
      obtain rfl := Option.some.inj look
      rw [S.mode'.1] at joins
      exact absurd joins Bool.false_ne_true
    obtain ⟨p, hp, eq⟩ := S.run.stage.sites.covers t (List.mem_of_find?_eq_some (S.old look ne)) z
      (by rw [← S.level_same]; exact level) joins
    by_cases same : p.site.starter.id = o.site.starter.id
    · exact ⟨_, went_mem S.mem, same.symm.trans eq⟩
    · exact ⟨p, went_old hp same, eq⟩

/-- A binding of the member that is none of its activations', before the step or
after it, holds nothing below where it holds nothing in the run. -/
theorem below_none {act : ActId} {name : String} (own : x.id <+: act.1) (was : act ∉ x.activations)
    (off : act ∉ x'.activations) (reg : o.region (.binding act name))
    (copy : copyRoot o (.binding act name) = false) (empty : v₁.store.root? (.binding act name) = none) :
    m'.store.root? (.binding act name) = none := by
  by_cases hit : ∃ y ∈ log, (o.site.onStack x.id y.place).covers ⟨.binding act name, []⟩ = true
  · obtain ⟨y, hy, cover⟩ := hit
    have stack := S.plain hy cover fun cl hc => by
      cases hit : (o.site.starter.reached cl.cell).covers ⟨.binding act name, []⟩ with
      | false => rfl
      | true => exact absurd own (cell_off S.run hc (ov_covers_iff.mp hit).1.symm S.run.listed)
    have accessed := S.beside.accessed y hy
    rw [stack] at accessed cover
    exact root_none (observe_under (SerialBeside.agrees_of_projects accessed) cover) empty
  · refine root_none (S.beside.kept ⟨.binding act name, []⟩ (fun act' name' eq h => ?_) (S.binding_kept rfl)
      fun y hy _ => ?_) ?_
    · obtain ⟨rfl, _⟩ := Root.binding.inj eq
      exact h.elim was off
    · cases cover : (o.site.onStack x.id y.place).covers ⟨.binding act name, []⟩ with
      | false => rfl
      | true => exact absurd ⟨y, hy, cover⟩ hit
    · obtain ⟨q, red, roots, acts⟩ := lowered S.between S.mem S.first
      exact (lowered_root roots acts reg copy (Bool.eq_false_iff.mpr fun mine =>
        was (List.contains_iff_mem.mp mine))).1.trans (gone_root S.run red own was name)

/-- A root of the region that is no copy and no binding of the member holds
below what `G` does, where `G` holds in each cell what the run does in its copy,
nothing at a member that completed before, and elsewhere what the machine after
the step holds. -/
theorem outer_root {G : Store} {r : Root} (reg : o.region r) (copy : copyRoot o r = false)
    (out : ∀ act name, r = .binding act name → ¬ x.id <+: act.1)
    (cells : ∀ i cl, o.site.cells[i]? = some cl →
      PlaceProjects G (o.site.starter.reached cl.cell) v₁.store (copyPlace (x.id, 0) i))
    (gone : ∀ act ∈ ended o n, ∀ name, r = .binding act name → G.root? r = none)
    (rest : (∀ act ∈ ended o n, ∀ name, r ≠ .binding act name) → ∀ p : Place, p.root = r →
      (∀ cl ∈ o.site.cells, (o.site.starter.reached cl.cell).covers p = false) →
        G.observe p = n'.store.observe p) :
    m'.store.root? r = G.root? r := by
  obtain ⟨q, red, roots, acts⟩ := lowered S.between S.mem S.first
  obtain ⟨below, there⟩ := lowered_root roots acts reg copy (own_free S.run out)
  by_cases over : ∃ act ∈ ended o n, ∃ name, r = .binding act name
  · obtain ⟨act, ha, name, rfl⟩ := over
    rw [gone act ha name rfl]
    obtain ⟨z, hz, rfl⟩ := ended_mem ha
    rw [S.sibling_root hz (fun e => out _ _ rfl (by rw [e]; exact Lineage.self _)) name, below]
    exact ended_root S.run red ha name
  have over : ∀ act ∈ ended o n, ∀ name, r ≠ .binding act name := fun act ha name eq => over ⟨act, ha, name, eq⟩
  refine root_of_observe fun p hp => ?_
  subst hp
  by_cases cell : ∃ cl ∈ o.site.cells, (o.site.starter.reached cl.cell).covers p = true
  · obtain ⟨cl, hc, cover⟩ := cell
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hc
    have left := S.beside.cells i cl hi
    have right := cells i cl hi
    exact observe_under (SerialBeside.agrees_of_projects
      ⟨left.1.trans right.1.symm, fun d => (left.2 d).trans (right.2 d).symm⟩) cover
  · have off : ∀ cl ∈ o.site.cells, (o.site.starter.reached cl.cell).covers p = false := fun cl hc =>
      Bool.eq_false_iff.mpr fun cover => cell ⟨cl, hc, cover⟩
    rw [rest over p rfl off]
    refine S.level_observe out (fun freed => (S.freed _ freed).2 o S.mem reg) off ?_
    exact (ReplayEdits.observe_of_root below there).trans (filled_observe S.run red off over)

/-- Another open site has its region apart from the member's. -/
theorem region_apart {p : LevelSite P} (hp : p ∈ os) (ne : p.site.starter.id ≠ o.site.starter.id) :
    (∀ r, o.region r → ¬ p.region r) ∧ ∀ act, o.actRegion act → ¬ p.actRegion act := by
  obtain ⟨w, wp, _⟩ := S.run.stage.waiter hp
  obtain ⟨z, _, ctx, apart⟩ := contexts_apart S.run.stage.all S.between.path S.run.stage.live S.run.waiter wp
    (fun e => ne (by rw [← S.run.waiter.id, ← wp.id, e]))
  exact regions_apart S.run.stage.all S.run.stage.reach S.run.stage.live S.run.waiter wp ctx apart

/-- `M` is related to the machine after the step, where its store is off the
site's region the one the step left below, and the site with new machines put
back holds what `M` does in the region and at the starter. -/
theorem level_of {b w M : Machine P} (roots : ∀ r, ¬ o.region r → M.store.root? r = m'.store.root? r)
    (acts : ∀ act, ¬ o.actRegion act → (act ∈ M.store.acts ↔ act ∈ m'.store.acts))
    (here : ∃ r, (went o b w).lower n' = some r ∧
      (∀ X, o.region X → M.store.root? X = r.store.root? X) ∧
      (∀ act, o.actRegion act → (act ∈ M.store.acts ↔ act ∈ r.store.acts)) ∧
      (M.strand? o.site.starter.id).map Strand.bare = (r.strand? o.site.starter.id).map Strand.bare)
    (others : ∀ s, s ≠ o.site.starter.id → M.strand? s = m.strand? s)
    (members : ∀ z, z ∈ M.members ↔
      z ∈ n'.members.map fun (w, key) => (w, { key with taken := key.taken && key.origin.length != L })) :
    M.LevelAt L n' (wentAll os o b w) := by
  have holds := S.between.holds
  refine ⟨fun p hp => ?_, fun r out => ?_, fun act out => ?_, fun s level => ?_, fun s level ne => ?_, members⟩
  · rcases went_cases hp with rfl | ⟨old, ne⟩
    · exact here
    · obtain ⟨⟨_, same⟩, below, belowActs⟩ := S.other old ne
      obtain ⟨r, low, rootsP, actsP, starter⟩ := holds.sites p old
      obtain ⟨_, _, known⟩ := S.run.stage.waiter old
      obtain ⟨r', low', kept⟩ := known.lower_same same low
      obtain ⟨apart, apartActs⟩ := S.region_apart old ne
      refine ⟨r', low', fun X hX => (roots X fun mine => apart X mine hX).trans ((below X hX).trans
          ((rootsP X hX).trans (kept.roots X hX).symm)),
        fun act ha => (acts act fun mine => apartActs act mine ha).trans ((belowActs act ha).trans
          ((actsP act ha).trans (kept.acts act ha).symm)), ?_⟩
      rw [others _ ne, kept.starter]
      exact starter
  · have out := S.went_all (M := fun p => ¬ p.region r) out id
    refine (roots r (out o S.mem)).trans ?_
    have acts : ∀ act name, r = .binding act name → (act ∈ m.store.acts ↔ act ∈ n.store.acts) := by
      intro act name eq
      refine holds.acts act fun p hp inside => out p hp ?_
      rw [eq]
      exact inside
    by_cases freed : n.Frees x r
    · exact (S.freed r freed).1
    refine root_of_observe fun p hp => ?_
    subst hp
    refine S.level_observe (fun act name eq pre => out o S.mem ?_) freed (fun cl hc => ?_)
      (ReplayEdits.observe_of_root (holds.roots _ out) (exists_like acts))
    · rw [eq]
      exact region_member S.run.listed pre name
    · refine Bool.eq_false_iff.mpr fun cover => out o S.mem (region_targets ⟨cl, hc, ?_⟩)
      exact (ov_covers_iff.mp cover).1.symm
  · have out := S.went_all (M := fun p => ¬ p.actRegion act) out id
    have own : ¬ x.id <+: act.1 := fun pre => out o S.mem (.inl ⟨x.id, S.run.listed, pre⟩)
    refine (acts act (out o S.mem)).trans ?_
    exact (S.beside.others act fun ha => own (S.acts_own ha)).trans
      ((holds.acts act out).trans (outer_acts S.run S.step own))
  · rw [S.level_same] at level
    have ne : s ≠ o.site.starter.id := by
      intro eq
      have no := S.run.waiter.no_member (state S.run)
      rw [S.run.waiter.id, ← eq, level] at no
      cases no
    exact (others s ne).trans (holds.gone s level)
  · rw [S.level_same] at level
    have old := S.went_all (M := fun p => p.site.starter.id ≠ s) ne id
    have away : s ≠ x.id := by
      intro eq
      rw [eq, level_member.mpr ⟨k, S.run.taken, S.run.level⟩] at level
      cases level
    rw [others s (Ne.symm (old o S.mem)), S.strand_same away]
    exact holds.strands s level old

end Moved

namespace Stepped
variable (S : Stepped c env J T L m n m' n' os o x x' st later k a₁ v₁ a v log)
include S

theorem sites' : n'.LevelSites c env T L (wentAll os o a v) :=
  S.sites_open (open_after S.run S.mem S.first S.step S.runs S.active S.fits)

theorem first' : ((went o a v).split n').2 = x' :: later :=
  (split_after S.run S.first S.step S.now S.active).2

theorem ends : ended (went o a v) n' = ended o n :=
  congrArg (List.map fun z : Strand P => ((z.id, 0) : ActId))
    (split_after S.run S.first S.step S.now S.active).1

theorem run' : ∃ key, Runner c env J T L n' (wentAll os o a v) (went o a v) x' st key := by
  obtain ⟨st', key, h⟩ := runner_at ⟨S.run.stage.all, S.reach', S.live', S.sites'⟩ (went_mem S.mem) S.first'
  obtain rfl : st' = st := Option.some.inj (h.known.look.symm.trans S.starter')
  exact ⟨key, h⟩

variable (h : Runner c env J T L n' (wentAll os o a v) (went o a v) x' st k')
include h

/-- A binding of the member that is none of its activations' after the step
holds nothing below. -/
theorem gone_below {act : ActId} {name : String} (own : x.id <+: act.1) (off : act ∉ x'.activations)
    (plain : ¬ (Root.binding act name).copyOf x.id) (reg : o.region (.binding act name))
    (copy : copyRoot o (.binding act name) = false) : m'.store.root? (.binding act name) = none := by
  have keeps := kept_bindings S.run S.first S.runs
  have own' : x'.id <+: act.1 := by
    rw [S.id']
    exact own
  have empty : v₁.store.root? (.binding act name) = none := by
    rw [← keeps.roots]
    cases found : v.store.root? (.binding act name) with
    | none => rfl
    | some _ =>
      have there : act ∈ v.store.acts := varied_bound h S.first' act name (by
        show (v.store.root? _).isSome = true
        rw [found]
        rfl)
      exact absurd (held_own h ((own_acts h own').mpr there) own') off
  by_cases was : act ∈ x.activations
  · rw [(S.beside.own act (.inl was)).2 name plain]
    exact empty
  exact S.below_none own was off reg copy empty

/-- In the site's region the starter's store is that of the site put back. -/
theorem region_root (red' : o.reduced n' = some q') {r : Root} (reg : o.region r) :
    m'.store.root? r = ((went o a v).inPlace x' q'.store).root? r := by
  have keeps := kept_bindings S.run S.first S.runs
  obtain ⟨q, red, roots, acts⟩ := lowered S.between S.mem S.first
  rw [inPlace_root]
  by_cases copy : copyRoot (went o a v) r = true
  · rw [ite_eq_left copy]
    have copy : copyRoot o r = true := copy
    obtain ⟨z, hz, name, rfl, pre⟩ : ∃ z ∈ o.ids, ∃ name, r = .binding (z, 0) name ∧
        name.startsWith copyPrefix = true := by
      cases r with
      | binding act name =>
        obtain ⟨z, i⟩ := act
        cases i with
        | zero =>
          have test : (o.ids.contains z && name.startsWith copyPrefix) = true := copy
          obtain ⟨hz, pre⟩ := Bool.and_eq_true_iff.mp test
          exact ⟨z, List.contains_iff_mem.mp hz, name, rfl, pre⟩
        | succ _ => exact absurd copy Bool.false_ne_true
      | _ => exact absurd copy Bool.false_ne_true
    by_cases same : z = x.id
    · exact S.beside.copies _ ⟨by rw [same], pre⟩
    · rw [S.sibling_root hz same name, roots _ reg, inPlace_root, ite_eq_left copy]
  rw [ite_eq_right copy]
  have copy : copyRoot o r = false := Bool.eq_false_iff.mpr copy
  have plain : ¬ r.copyOf x.id := by
    intro is
    refine Bool.eq_false_iff.mp copy ?_
    cases r with
    | binding act name =>
      obtain ⟨rfl, pre⟩ := is
      exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr S.run.listed, pre⟩
    | _ => exact is.elim
  by_cases mine : SerialSites.ownRoot x' r = true
  · rw [ite_eq_left mine]
    cases r with
    | binding act name =>
      have ha : act ∈ x'.activations := List.contains_iff_mem.mp mine
      rw [(S.beside.own act (.inr ha)).2 name plain]
      exact (keeps.roots act name).symm
    | _ => exact absurd mine Bool.false_ne_true
  rw [ite_eq_right mine]
  by_cases own : ∃ act name, r = .binding act name ∧ x.id <+: act.1
  · obtain ⟨act, name, rfl, own⟩ := own
    have off : act ∉ x'.activations := fun ha => mine (List.contains_iff_mem.mpr ha)
    rw [gone_root h red' (by rw [S.id']; exact own) off name]
    exact S.gone_below h own off plain reg copy
  have out : ∀ act name, r = .binding act name → ¬ x.id <+: act.1 := fun act name eq pre => own ⟨act, name, eq, pre⟩
  refine S.outer_root reg copy out (fun i cl hi => ?_) (fun act ha name eq => ?_) fun over p hp off => ?_
  · have right := filled_cell h S.first' red' hi
    rw [S.id'] at right
    exact ReplayEdits.projects_right (keeps.roots (x.id, 0) (copyName i)).symm
      (exists_like fun act name _ => by rw [keeps.acts]) right
  · rw [eq]
    exact ended_root h red' (by rw [S.ends]; exact ha) name
  · subst hp
    exact filled_observe h red' off fun act ha name root => over act (by rw [← S.ends]; exact ha) name root

/-- So are its activations. -/
theorem region_acts (red' : o.reduced n' = some q') {act : ActId} (reg : o.actRegion act) :
    act ∈ m'.store.acts ↔ act ∈ q'.store.acts := by
  obtain ⟨q, red, _, acts⟩ := lowered S.between S.mem S.first
  have right := reduced_acts (o := went o a v) red' (a := act)
  by_cases own : x.id <+: act.1
  · have own' : x'.id <+: act.1 := by
      rw [S.id']
      exact own
    refine Iff.trans ?_ (right.trans ⟨And.left, fun t => ⟨t, not_ended h own'⟩⟩).symm
    by_cases ha : act ∈ x.activations ∨ act ∈ x'.activations
    · have here := own_acts h own'
      have here : act ∈ n'.store.acts ↔ act ∈ v.store.acts := here
      rw [here, (kept_bindings S.run S.first S.runs).acts]
      exact (S.beside.own act ha).1
    · constructor
      · intro t
        have t := ((reduced_acts red).mp ((acts act reg).mp ((S.beside.others act ha).mp t))).1
        exact absurd (.inl (held_own S.run t own)) ha
      · intro t
        exact absurd (.inr (held_own h t own')) ha
  · refine (S.beside.others act fun ha => own (S.acts_own ha)).trans ((acts act reg).trans
      ((reduced_acts red).trans (Iff.trans ?_ right.symm)))
    rw [S.ends, outer_acts S.run S.step own]

end Stepped

/-! ## The starter's record -/

/-- The starter's record with the member that runs stacked on it. -/
theorem stacked_cons (o : LevelSite P) (st : Strand P) {z : Strand P} (later : List (Strand P))
    (mode : z.mode = .run) (hold : z.holding = []) :
    stacked o st (z :: later) = { Strand.goto { st with mode := .run } o.site.next with
      frames := z.frames ++ later.flatMap (·.frames) ++ (Strand.goto { st with mode := .run } o.site.next).frames
      mode := .run
      pending := z.pending.map (Pending.onStack o.site z.id)
      holding := st.holding
      readOnly := st.readOnly } := by
  simp only [stacked, mode, hold, List.isEmpty_nil, ↓reduceIte]

theorem Stepped.starter_bare (S : Stepped c env J T L m n m' n' os o x x' st later k a₁ v₁ a v log)
    {y y' : Strand P} (look : m.strand? o.site.starter.id = some y)
    (now : y'.bare = ({ y with
      frames := x'.frames ++ later.flatMap (·.frames) ++ (Strand.goto o.site.starter o.site.next).frames
      pending := x'.pending.map (Pending.onStack o.site x.id) } : Strand P).bare) :
    y'.bare = (stacked (went o a v) st (x' :: later)).bare := by
  obtain ⟨w, look', bare, _⟩ := S.between.starter S.mem S.run.waiter S.run.known
  rw [S.run.waiter.id, look] at look'
  obtain rfl : y = w := Option.some.inj look'
  obtain ⟨_, _, control, _⟩ := S.run.position.control
  rw [S.first, stacked_cons o st later control.2.2.2.2.2.1
    (((state S.run).get S.run.look).empty control.2.2.2.2.2.2.2.2.1)] at bare
  rw [stacked_cons (went o a v) st later S.mode'.1 ((S.state'.get S.now).empty S.mode'.2), S.id']
  obtain ⟨st', waits, _, _, frames⟩ := S.run.site.waiting
  obtain rfl : st' = st := Option.some.inj (waits.symm.trans S.run.known.look)
  have stack := goto_frames (p := { st' with mode := .run }) (q := o.site.starter) frames o.site.next
  have edited := congrArg (fun w : Strand P => ({ w with
      frames := x'.frames ++ later.flatMap (·.frames) ++ (Strand.goto { st' with mode := .run } o.site.next).frames
      pending := x'.pending.map (Pending.onStack o.site x.id) } : Strand P)) bare
  rw [← stack] at now
  exact now.trans edited

/-! ## The machines related again -/

theorem Stepped.level (S : Stepped c env J T L m n m' n' os o x x' st later k a₁ v₁ a v log)
    {y y' : Strand P} (look : m.strand? o.site.starter.id = some y)
    (look' : m'.strand? o.site.starter.id = some y')
    (now : y'.bare = ({ y with
      frames := x'.frames ++ later.flatMap (·.frames) ++ (Strand.goto o.site.starter o.site.next).frames
      pending := x'.pending.map (Pending.onStack o.site x.id) } : Strand P).bare)
    (others : ∀ s, s ≠ o.site.starter.id → m'.strand? s = m.strand? s)
    (members : ∀ z, z ∈ m'.members ↔
      z ∈ n'.members.map fun (w, key) => (w, { key with taken := key.taken && key.origin.length != L })) :
    m'.LevelAt L n' (wentAll os o a v) := by
  obtain ⟨_, h⟩ := S.run'
  refine S.level_of (fun _ _ => rfl) (fun _ _ => Iff.rfl) ?_ others members
  obtain ⟨q, red, _⟩ := lowered S.between S.mem S.first
  obtain ⟨r, red', _⟩ := reduced_after S.run S.mem S.first S.step S.runs.matched S.now S.active red
  have low : (went o a v).lower n' = some _ := lower_some.mpr ⟨st, r, S.starter', red', rfl⟩
  refine ⟨_, low, fun X hX => ?_, fun act ha => ?_, ?_⟩
  · rw [S.first']
    exact S.region_root h red' hX
  · rw [S.first']
    refine (S.region_acts h red' ha).trans ?_
    show act ∈ r.store.acts ↔ act ∈ (placed (went o a v) r.store (x' :: later)).acts
    rw [placed_acts]
  · rw [Known.lower_starter h.known low, S.first']
    show (m'.strand? o.site.starter.id).map Strand.bare = _
    rw [look']
    exact congrArg some (S.starter_bare look now)

end

end Kernel.SerialMemberRebuilt

namespace Kernel

open SerialSites SerialMember SerialMemberRuns SerialMemberRebuilt in
theorem memberLevelRebuilt : MemberLevelRebuilt := by
  intro C P Q _ c env J T L m n m' n' os o x x' later y y' a₁ v₁ a v log faithful run step now active goes
    logs beside freed look' bare others members
  obtain ⟨st, k, h⟩ := runner faithful run
  obtain ⟨x₂, B⟩ := beside_of h run.first step (a₁ := a₁) (v₁ := v₁) (a := a) (v := v)
    ⟨goes.matched, goes.beside, goes.cleaned, goes.after, goes.rested⟩
  obtain rfl : x' = x₂ := Option.some.inj (now.symm.trans B.position.strand)
  have S : Stepped c env J T L m n m' n' os o x x' st later k a₁ v₁ a v log :=
    ⟨⟨h, running_between faithful run, run.listed, run.first, step, now, B, logs, beside, freed⟩, active⟩
  exact ⟨S.sites', S.level run.starter look' bare others members⟩

end Kernel
