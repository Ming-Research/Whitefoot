module

public import Whitefoot.ConcurrencyProof.SerialMemberOwed
public import Whitefoot.ConcurrencyProof.SerialOutside

/-!
# The two runs beside a step of the running member

`memberRunsExtend`: a step of the running member is one of the kinds
`MemberTakes` tells, so the run from its launch goes on beside it, and with it
the run `LevelSite.varied` (`runs`). The cleanup of objects that the runs then
do empties no binding (`cleaned_along`). What the runs compare with after the step
follows from where they go on alone (`Beside`, `beside_of`).

The step writes only where the run from the launch does in its step, or the
root of an object it cleans up (`observes`), and begins and ends activations of
the member alone (`outer_acts`). So the cells and the copies of the members
that completed hold what they held (`alike`), and the site stays open
(`open_after`).
-/

@[expose] public section


namespace Kernel.SerialMemberRuns

open SerialSites SerialMember SerialMemberStart SerialMemberPlaces SerialMemberTwin SerialMemberOwed

/-! ## An object's cleanup empties no binding -/

/-- The second store has the activations and the bindings of the first. -/
structure Keeps (s t : Store) : Prop where
  acts : t.acts = s.acts
  roots : ∀ a name, t.root? (.binding a name) = s.root? (.binding a name)

section cleanup
variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q} {den : Denotes Q}
  {T : CellDomain} {n u u' a a' v : Machine P} {b : MemberSite P} {z : StrandId} {k : MemberKey}
  {copies : Store}

theorem cleanup_keeps (step : stepBy c env u z = some u') (owes : u.OwesCleanup z)
    (inv : OtherStep.Inv u) (quiet : ReplayCleanup.Quiet z u) : Keeps u.store u'.store := by
  obtain ⟨t, owed, rest, look, pend, no⟩ := owes
  obtain ⟨next, e, raw⟩ := stepBy_next step
  have done := ReplaySteps.commitOf step raw
  obtain ⟨live, ⟨t', look', active⟩, room⟩ := stepStrand_next_shape raw
  obtain rfl : t = t' := Option.some.inj (look.symm.trans look')
  rw [stepStrand_pending live look active room pend] at raw
  have mem : owed ∈ t.pending := by
    rw [pend]
    exact List.mem_cons_self
  obtain ⟨_, _, cleaned⟩ := ReplayCleanup.cleanedStep (inv.owes t (List.mem_of_find?_eq_some look)) mem
    (quiet t look owed mem) no raw
  rw [done]
  cases cleaned with
  | ended _ _ _ store _ _ _ =>
    rw [store]
    exact ⟨rfl, fun _ _ => rfl⟩
  | @released _ ob _ _ _ _ _ _ _ _ _ midStore _ _ ends _ _ _ store =>
    rw [store.trans (ends.store.trans midStore)]
    refine ⟨rfl, fun act name => Store.root?_setRoot_other _ _ ?_⟩
    intro eq
    cases kind : ob.kind <;> rw [kind] at eq <;> cases eq

theorem other_along (path : StepsAlone c env z (fun _ => True) u u') : OtherStep.Inv u → OtherStep.Inv u' := by
  induction path with
  | refl => exact id
  | step _ _ _ _ move _ ih => exact fun inv => ih (OtherStep.Inv.step (src := .strand z) inv move).next

/-- A run alone from other copies meets the invariant every step keeps. -/
theorem copied_inv (occ : b.Occurs c env n)
    (alone : StepsAlone c env.solo z (fun _ => True) { b.start with store := copies } v) : OtherStep.Inv v := by
  have base : OtherStep.Inv b.start :=
    OtherStep.Inv.path (occ.1.tail (s := .strand b.starter.id) occ.2.2.2.2.2.2.2.1) (OtherStep.Inv.start c)
  exact other_along alone ⟨base.dead, fun t ht => ReplayCleanup.owesSame (fun _ => rfl) (base.owes t ht)⟩

/-- The cleanup of objects the run from the launch does, the run compared with
it does too, and keeps its bindings. -/
theorem cleaned_along (mf : MemberFacts c env J V den T n) (live : n.ended = none)
    (sound : b.Contributions c env T) (occ : b.Occurs c env n) (starts : b.Starts z k)
    (legal : b.CopyStarts T z copies) (steps : StepsAlone c env.solo z (·.OwesCleanup z) a a') :
    StepsAlone c env.solo z (fun _ => True) b.start a → ∀ v, Twin z a v →
    StepsAlone c env.solo z (fun _ => True) { b.start with store := copies } v → OtherStep.Inv v →
      ∃ v', StepsAlone c env.solo z (·.OwesCleanup z) v v' ∧ Twin z a' v' ∧ Keeps v.store v'.store := by
  induction steps with
  | refl => exact fun _ v tw _ _ => ⟨v, .refl _, tw, rfl, fun _ _ => rfl⟩
  | step u u₁ _ owing move _ ih =>
    intro path v tw alone inv
    obtain ⟨v₁, moveV, tw₁, _⟩ := twin_next sound occ starts legal path alone tw.strand move
    have quiet : ReplayCleanup.Quiet z v := fun s look =>
      PendingStep.soloQuiet mf live (member_start occ starts) path s (tw.strand.symm.trans look)
    have owes := owing_same tw owing
    have first := cleanup_keeps moveV owes inv quiet
    obtain ⟨v', rest, last, keep⟩ := ih (ChildLocal.snoc path move) v₁ tw₁ (ChildLocal.snoc alone moveV)
      (OtherStep.Inv.step (src := .strand z) inv moveV).next
    exact ⟨v', .step _ _ _ owes moveV rest, last, keep.acts.trans first.acts,
      fun act name => (keep.roots act name).trans (first.roots act name)⟩

end cleanup

section
variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {T : CellDomain} {L : Nat}
  {n n' : Machine P} {os : List (LevelSite P)} {o : LevelSite P} {x x' st : Strand P} {later : List (Strand P)}
  {k : MemberKey} {a₁ v₁ a v : Machine P}

/-! ## The runs go on -/

/-- The running member's step, by the steps `MemberTakes` tells: a site it
reaches is of an origin too long to be overlapped at this level. -/
theorem takes (h : Runner c env J T L n os o x st k) (step : stepBy c (env.below (L + 1)) n x.id = some n') :
    ∃ x', MemberTakes.MemberTakes c (env.below (L + 1)) n x.id k o.site.start o.actual n' x' := by
  obtain ⟨_, _, mf⟩ := SerialMemberStart.facts h
  have place : ∀ p, MemberNeeds c (env.below (L + 1)) o.actual x.id p →
      PlaceAgrees n.store o.actual.store p := fun p need =>
    (memberPlacesStable C P Q c (env.below (L + 1)) J _ _ T n mf x.id k x h.taken.1 h.taken.2 h.stage.live
      h.live).1 o.site.start o.actual h.position p need
  have moved : MemberTakes.MemberTransfer c (env.below (L + 1)) n x.id k x o.site.start o.actual n' := by
    by_cases empty : x.pending = []
    · exact (MemberRows.rowTransfer mf empty h.taken.2 h.taken.1 h.stage.live h.position h.live
        place).preserved step
    · exact (pendingTransfer mf empty h.taken.2 h.taken.1 h.stage.live h.position h.live place).preserved step
  obtain ⟨t, takes | ⟨b, ids, wait, _, _, starter, _⟩⟩ := moved
  · exact ⟨t, takes⟩
  · exfalso
    obtain ⟨_, _, _, _, ⟨fs, frames⟩, _, on, _⟩ := wait.launch
    rw [starter] at frames
    obtain ⟨t', lookA, control, _⟩ := h.position.control
    have same : x.frames = t'.frames := control.1
    have under := ((PendingStep.soloRecord h.position.birth h.position.alone lookA).origins b.frame
      (by rw [← same, frames]; exact List.mem_cons_self)).1
    obtain ⟨i, edge⟩ := h.waiter.members _ h.listed
    have on : (env.overlap b.frame.origin (b.before.counts b.frame.origin).sites &&
        decide (b.frame.origin.length < L + 1)) = true := on
    have short := of_decide_eq_true (Bool.and_eq_true_iff.mp on).2
    have le := Lineage.lengthLe under
    rw [edge, List.length_append, h.waiter.level, List.length_singleton] at le
    omega

/-- How the member's step stands to the step of the run from the launch. -/
def Matched (c : C) (env : Env) (o : LevelSite P) (z : StrandId) (n n' a₁ : Machine P) : Prop :=
  (n.OwesCleanup z ∧ a₁ = o.actual) ∨ (¬ n.OwesCleanup z ∧ MemberTakes.Matches c env z n n' o.actual a₁)

/-- The two runs go on beside a step of the running member. -/
theorem runs (h : Runner c env J T L n os o x st k) (first : (o.split n).2 = x :: later)
    (step : stepBy c (env.below (L + 1)) n x.id = some n') :
    ∃ (x' : Strand P) (a₁ v₁ a v : Machine P), o.GoesOn c (env.below (L + 1)) x.id n a₁ v₁ a v ∧
      MemberPosition c (env.below (L + 1)) n' x.id k x' o.site.start a ∧
      Matched c (env.below (L + 1)) o x.id n n' a₁ := by
  obtain ⟨x', a₁, a, pos, path, how⟩ := takes h step
  obtain ⟨_, _, copies, r, legal, _, _, alone, _⟩ := h.site.running x later first
  obtain ⟨_, _, mf⟩ := SerialMemberStart.facts h
  have occ := h.site.launch
  have next : ∃ v₁, ((n.OwesCleanup x.id ∧ a₁ = o.actual ∧ v₁ = o.varied) ∨
        (¬ n.OwesCleanup x.id ∧ stepBy c (env.below (L + 1)).solo o.actual x.id = some a₁ ∧
          stepBy c (env.below (L + 1)).solo o.varied x.id = some v₁)) ∧ Twin x.id a₁ v₁ ∧
      StepsAlone c (env.below (L + 1)).solo x.id (fun _ => True) o.site.start a₁ ∧
      StepsAlone c (env.below (L + 1)).solo x.id (fun _ => True) { o.site.start with store := copies } v₁ := by
    rcases how with ⟨owes, eq⟩ | ⟨none_, matched⟩
    · rw [eq]
      exact ⟨o.varied, .inl ⟨owes, rfl, rfl⟩, h.twin, h.position.alone, alone⟩
    · obtain ⟨v₁, move, tw, _⟩ := twin_step h first matched.1
      exact ⟨v₁, .inr ⟨none_, matched.1, move⟩, tw, ChildLocal.snoc h.position.alone matched.1,
        ChildLocal.snoc alone move⟩
  obtain ⟨v₁, how', tw, pathA, pathV⟩ := next
  obtain ⟨v, rest, last, _⟩ := cleaned_along mf h.stage.live (mf.sites o.site occ).2 occ h.starts legal path pathA v₁
    tw pathV (copied_inv occ pathV)
  refine ⟨x', a₁, v₁, a, v, ⟨how', ⟨tw.strand, tw.trace⟩, ⟨path, rest⟩, ⟨last.strand, last.trace⟩, ?_⟩, pos, how⟩
  rintro ⟨t, owed, rest', look, pend, no⟩
  obtain ⟨t', look', control, _⟩ := pos.control
  obtain rfl := Option.some.inj (look.symm.trans look')
  have yes := control.2.2.2.2.1 owed (by rw [pend]; rfl)
  rw [no] at yes
  cases yes

/-- A strand that does the cleanup it owes stops at one machine. -/
theorem rests_once {z : StrandId} {u w : Machine P}
    (path : StepsAlone c env z (fun m => m.OwesCleanup z) u w) (rest : ¬ w.OwesCleanup z) :
    ∀ {w' : Machine P}, StepsAlone c env z (fun m => m.OwesCleanup z) u w' → ¬ w'.OwesCleanup z → w = w' := by
  induction path with
  | refl =>
    intro w' other _
    cases other with
    | refl => rfl
    | step _ _ _ owes _ _ => exact absurd owes rest
  | step u u₁ _ owes move _ ih =>
    intro w' other rest'
    cases other with
    | refl => exact absurd owes rest'
    | step _ u₂ _ _ move' more =>
      obtain rfl := Option.some.inj (move.symm.trans move')
      exact ih rest more rest'

/-- Where the runs that went on beside a step of the member stand. -/
structure Beside (c : C) (env : Env) (o : LevelSite P) (x x' : Strand P) (k : MemberKey) (n n' : Machine P)
    (a₁ v₁ a v : Machine P) : Prop where
  goes : o.GoesOn c env x.id n a₁ v₁ a v
  position : MemberPosition c env n' x.id k x' o.site.start a
  matched : Matched c env o x.id n n' a₁
  once : Twin x.id a₁ v₁
  twin : Twin x.id a v
  varied : StepsAlone c env.solo x.id (fun _ => True) o.varied v

/-- Beside the member's step each run takes a step, or none. -/
theorem one_on (goes : o.GoesOn c env x.id n a₁ v₁ a v) :
    StepsAlone c env.solo x.id (fun _ => True) o.actual a₁ ∧
      StepsAlone c env.solo x.id (fun _ => True) o.varied v₁ := by
  rcases goes.matched with ⟨_, eq, eq'⟩ | ⟨_, move, move'⟩
  · rw [eq, eq']
    exact ⟨.refl _, .refl _⟩
  · exact ⟨.step _ _ _ trivial move (.refl _), .step _ _ _ trivial move' (.refl _)⟩

theorem beside_of (h : Runner c env J T L n os o x st k) (first : (o.split n).2 = x :: later)
    (step : stepBy c (env.below (L + 1)) n x.id = some n')
    (goes : o.GoesOn c (env.below (L + 1)) x.id n a₁ v₁ a v) :
    ∃ x', Beside c (env.below (L + 1)) o x x' k n n' a₁ v₁ a v := by
  obtain ⟨x', b₁, w₁, b, w, goes', pos, how⟩ := runs h first step
  have same : a₁ = b₁ := by
    rcases goes.matched with ⟨owes, eq, _⟩ | ⟨none_, move, _⟩ <;>
      rcases goes'.matched with ⟨owes', eq', _⟩ | ⟨none', move', _⟩
    · exact eq.trans eq'.symm
    · exact absurd owes none'
    · exact absurd owes' none_
    · exact Option.some.inj (move.symm.trans move')
  subst same
  obtain rfl : a = b := rests_once goes.cleaned.1 goes.rested goes'.cleaned.1 goes'.rested
  obtain ⟨_, _, copies, r, legal, _, _, alone, _⟩ := h.site.running x later first
  obtain ⟨_, _, mf⟩ := SerialMemberStart.facts h
  have occ := h.site.launch
  have sound := (mf.sites o.site occ).2
  have moved := one_on goes
  have onward := moved.2.trans (ReplayControl.weaken goes.cleaned.2)
  exact ⟨x', goes, pos, how,
    (SerialMember.twin sound occ h.starts legal (h.position.alone.trans moved.1) (alone.trans moved.2)
      goes.beside.1).1,
    (SerialMember.twin sound occ h.starts legal pos.alone (alone.trans onward) goes.after.1).1, onward⟩

/-! ## What the step leaves as it was -/

theorem stays_live (h : Runner c env J T L n os o x st k)
    (step : stepBy c (env.below (L + 1)) n x.id = some n') : n'.ended = none :=
  member_unended (env := env.below (L + 1)) step h.look ((state h).member h.look h.taken)
    (member_nonroot h.starts)

/-- The member's step begins and ends activations of the member alone. -/
theorem outer_acts (h : Runner c env J T L n os o x st k)
    (step : stepBy c (env.below (L + 1)) n x.id = some n') {act : ActId} (off : ¬ x.id <+: act.1) :
    act ∈ n.store.acts ↔ act ∈ n'.store.acts := by
  have step' : stepAt c (env.below (L + 1)) n (.strand x.id) = some n' := step
  have steps := h.stage.all.preserves (h.stage.reach.tail step') (stays_live h step)
  have adv : Lineage.Advance c (env.below (L + 1)) n' n n' x.id :=
    steps n n' _ h.stage.reach step' (.refl _)
      (steps.state ⟨h.stage.reach, .step _ _ _ (.strand x.id) step' (.refl _)⟩)
  have own : x.id <+: n.originOf x.id := by
    have origin : n.originOf x.id = x.origin := by simp [Machine.originOf, h.look]
    rw [origin]
    exact ((state h).get h.look).owner.under
  obtain ⟨ids, _, changes, kids, _⟩ := adv.locality
  rcases changes act with same | org | joined | ⟨len, fresh⟩
  · exact same
  · exact absurd (by rw [org]; exact own) off
  · obtain ⟨_, i, eq⟩ := kids _ joined
    exact absurd (by rw [eq]; exact Lineage.chain own ⟨[i], rfl⟩) off
  · obtain ⟨i, eq⟩ := fresh.child
    exact absurd (by rw [eq]; exact Lineage.chain own ⟨[i], rfl⟩) off

/-- An object's cleanup empties its root alone. -/
theorem cleanup_observes (h : Runner c env J T L n os o x st k)
    (step : stepBy c (env.below (L + 1)) n x.id = some n') (owes : n.OwesCleanup x.id) {p : Place}
    (freed : ¬ n.Frees x p.root) : n.store.observe p = n'.store.observe p := by
  obtain ⟨t, owed, rest, look, pend, no⟩ := owes
  have same : t = x := Option.some.inj (look.symm.trans h.look)
  rw [same] at pend
  obtain ⟨_, _, mf⟩ := SerialMemberStart.facts h
  have mem := List.mem_of_find?_eq_some h.look
  obtain ⟨next, e, raw⟩ := stepBy_next step
  have done := ReplaySteps.commitOf step raw
  obtain ⟨live, _, room⟩ := stepStrand_next_shape raw
  rw [stepStrand_pending live h.look h.live room pend] at raw
  obtain ⟨calm, _⟩ := PendingStep.actualCleanup mf mem ((state h).member h.look h.taken) pend no x
  obtain ⟨_, _, cleaned⟩ := ReplayCleanup.cleanedStep
    ((OtherStep.Inv.path h.stage.reach (OtherStep.Inv.start c)).owes x mem)
    (by rw [pend]; exact List.mem_cons_self) calm no raw
  rw [done]
  cases cleaned with
  | ended _ _ _ store _ _ _ => rw [store]
  | @released d ob _ _ _ _ _ found dead zero _ midStore _ _ ends _ _ _ store =>
    have ne : p.root ≠ ob.kind.root d := fun eq =>
      freed ⟨_, _, _, d, pend, ReplayCleanup.cleanup_clean found dead zero, eq⟩
    rw [store.trans (ends.store.trans midStore)]
    exact PlaceFrame.agrees_observe (ReplayEdits.agrees_of_root (Store.root?_setRoot_other _ _ ne).symm
      (ReplayEdits.rootExists_acts rfl _))

/-- A place shows after the member's step what it showed before, where no write
of the run from the launch covers it and the step neither begins nor ends its
binding nor empties its root. -/
theorem observes (h : Runner c env J T L n os o x st k)
    (step : stepBy c (env.below (L + 1)) n x.id = some n')
    (B : Matched c (env.below (L + 1)) o x.id n n' a₁) {p : Place}
    (acts : ∀ act name, p.root = .binding act name → (act ∈ n.store.acts ↔ act ∈ n'.store.acts))
    (freed : ¬ n.Frees x p.root)
    (away : ∀ e ∈ stepEvents o.actual a₁, ∀ y, e.kind = .access y → y.writes = true → y.place.covers p = false) :
    n.store.observe p = n'.store.observe p := by
  rcases B with ⟨owes, _⟩ | ⟨_, _, follows, _⟩
  · exact cleanup_observes h step owes freed
  · have moved := PlaceFrame.step (PlaceFrame.reached h.stage.reach) (src := .strand x.id)
      (show stepAt c (env.below (L + 1)) n (.strand x.id) = some n' from step)
    refine moved.observes (fun e he y kind writes => ?_) acts
    obtain ⟨e', he', y', kind', eq, writes'⟩ := follows e he y kind
    rw [← eq]
    exact away e' he' y' kind' (writes' writes)

/-- What the step of the run from the launch accesses keeps off the cells and
off the other members. -/
theorem logged (h : Runner c env J T L n os o x st k) (first : (o.split n).2 = x :: later)
    (B : Matched c (env.below (L + 1)) o x.id n n' a₁) {e : Event} (he : e ∈ stepEvents o.actual a₁)
    {y : Access} (kind : e.kind = .access y) :
    ReplayKeep.OnSite o.site (o.site.Uses c (env.below (L + 1))) x.id y.place ∧ Ordinary.Local n x.id y.place ∧
      ∀ act name, y.place.root = .binding act name → ¬ x.id <+: act.1 → ∀ z ∈ o.ids, ¬ z <+: act.1 := by
  rcases B with ⟨_, eq⟩ | ⟨_, move, _⟩
  · rw [eq, stepEvents, List.drop_eq_nil_of_le (by simp)] at he
    cases he
  · obtain ⟨_, _, _, access, _⟩ := twin_step h first move
    have he : e ∈ a₁.trace.toList.drop o.actual.trace.size := he
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he
    rw [List.getElem?_drop, Array.getElem?_toList] at hj
    exact event_places h move access (Nat.le_add_right _ _) hj kind

/-- The root a cleanup empties holds no cell of an open site. -/
theorem freed_apart (h : Runner c env J T L n os o x st k) {r : Root} (freed : n.Frees x r) :
    (∀ act name, r ≠ .binding act name) ∧
      ∀ q ∈ os, ∀ cl ∈ q.parts, (q.site.starter.reached cl.cell).root ≠ r := by
  obtain ⟨p, _, _, d, _, clean, eq⟩ := freed
  obtain ⟨ob, look, dead, _, place⟩ := ReplayCleanup.cleanup_some clean
  have root : r = ob.kind.root d := by rw [eq, place]
  constructor
  · intro act name eq'
    rw [root] at eq'
    cases kind : ob.kind <;> rw [kind] at eq' <;> cases eq'
  · intro q hq cl hc eq'
    rw [root] at eq'
    rcases cell_counted h hq hc with ⟨act, name, eq₂⟩ | ⟨i, ob', eq₂, look', alive, _⟩ <;> rw [eq'] at eq₂
    · cases kind : ob.kind <;> rw [kind] at eq₂ <;> cases eq₂
    · cases kind : ob.kind <;> rw [kind] at eq₂ <;> cases eq₂
      rw [look] at look'
      cases look'
      rw [dead] at alive
      cases alive

/-- The cells and the copies of the members that completed hold after the
member's step what they held. -/
theorem alike (h : Runner c env J T L n os o x st k) (mem : o ∈ os) (first : (o.split n).2 = x :: later)
    (step : stepBy c (env.below (L + 1)) n x.id = some n')
    (B : Matched c (env.below (L + 1)) o x.id n n' a₁) :
    SerialJoins.Alike st.reach (ended o n) o.parts n.store n'.store := by
  constructor
  · intro cl hc
    have to : cl.cell.redirectBy st.reach.redirect = o.site.starter.reached cl.cell := by
      rw [h.known.redirect]
      rfl
    rw [to]
    have keeps : ∀ q : Place, q.root = (o.site.starter.reached cl.cell).root →
        (∀ y : Place, y.overlaps (o.site.starter.reached cl.cell) = false → y.covers q = false) →
        n.store.observe q = n'.store.observe q := by
      intro q root off
      refine observes h step B (fun act name eq => ?_) (fun freed => ?_) (fun e he y kind _ => ?_)
      · exact outer_acts h step (cell_off h hc (root.symm.trans eq) h.listed)
      · exact (freed_apart h freed).2 o mem cl hc root.symm
      · exact off _ ((logged h first B he kind).1.apart (h.waiter.inside cl hc))
    refine ⟨PlaceFrame.observe_agrees _ _ _ fun q cover => ?_, StorePut.selectsEntry_of_observe ?_⟩
    · exact keeps q (ov_covers_iff.mp cover).1 fun y off => uncovered off cover
    · refine keeps _ rfl fun y off => ?_
      cases hit : y.covers ⟨(o.site.starter.reached cl.cell).root, (o.site.starter.reached cl.cell).path.dropLast⟩ with
      | false => rfl
      | true =>
        rw [ReplayKeep.overlaps_of_covers (ov_covers_trans hit (StorePut.parentCovers _))] at off
        cases off
  · intro act ha j
    obtain ⟨z, hz, rfl⟩ := ended_mem ha
    have off : ¬ x.id <+: z := fun own => not_ended h (a := (z, 0)) own ha
    have same : PlaceAgrees n.store n'.store (copyPlace (z, 0) j) := by
      refine PlaceFrame.observe_agrees _ _ _ fun q cover => ?_
      have root : q.root = .binding (z, 0) (copyName j) := (ov_covers_iff.mp cover).1
      refine observes h step B (fun act name eq => ?_) (fun freed => ?_) (fun e he y kind _ => ?_)
      · rw [root] at eq
        cases eq
        exact outer_acts h step off
      · exact (freed_apart h freed).1 _ _ root
      · cases hit : y.place.covers q with
        | false => rfl
        | true =>
          exfalso
          have eq : y.place.root = .binding (z, 0) (copyName j) := (ov_covers_iff.mp hit).1.symm.trans root
          exact (logged h first B he kind).2.2 _ _ eq off z hz (Lineage.self _)
    exact (same.2 _ (ov_covers_refl _)).symm

/-! ## The site stays open -/

/-- The first member that has not completed gets a new record: the members
before it completed, and those before and after it stay. -/
theorem split_first {f g : StrandId → Option (Strand P)} {z : StrandId}
    (named : ∀ s w, f s = some w → w.id = s) (was : f z = some x) (live : x.completed = false)
    (now : g z = some x') :
    ∀ {ids : List StrandId}, ids.Nodup → (∀ s ∈ ids, s ≠ z → g s = f s) →
      (ids.filterMap f).dropWhile (·.completed) = x :: later →
      ∃ before : List (Strand P), (∀ w ∈ before, w.completed = true) ∧
        ids.filterMap f = before ++ x :: later ∧ ids.filterMap g = before ++ x' :: later
  | [], _, _, h => by simp at h
  | s :: ids, nodup, same, h => by
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nodup
    have onward : ∀ t ∈ ids, t ≠ z → g t = f t := fun t ht => same t (List.mem_cons_of_mem _ ht)
    by_cases here : s = z
    · subst here
      have tail : ids.filterMap g = ids.filterMap f :=
        WinFacts.filterMap_congr_mem _ fun t ht => onward t ht fun e => fresh (e ▸ ht)
      rw [List.filterMap_cons_some was] at h ⊢
      rw [List.filterMap_cons_some now, tail]
      simp only [List.dropWhile_cons, live, Bool.false_eq_true, ↓reduceIte, List.cons.injEq, true_and] at h
      exact ⟨[], fun _ no => (List.not_mem_nil no).elim, congrArg (x :: ·) h, congrArg (x' :: ·) h⟩
    · have ih := split_first named was live now rest onward
      have eq := same s List.mem_cons_self here
      cases found : f s with
      | none =>
        rw [List.filterMap_cons_none found] at h ⊢
        rw [List.filterMap_cons_none (eq.trans found)]
        exact ih h
      | some w =>
        rw [List.filterMap_cons_some found] at h ⊢
        rw [List.filterMap_cons_some (eq.trans found)]
        cases done : w.completed with
        | true =>
          simp only [List.dropWhile_cons, done, ↓reduceIte] at h
          obtain ⟨before, all, eqF, eqG⟩ := ih h
          refine ⟨w :: before, fun v hv => ?_, congrArg (w :: ·) eqF, congrArg (w :: ·) eqG⟩
          rcases List.mem_cons.mp hv with eq | hv
          · rw [eq]
            exact done
          · exact all v hv
        | false =>
          exfalso
          simp only [List.dropWhile_cons, done, Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at h
          exact here ((named s w found).symm.trans ((congrArg Strand.id h.1).trans (named z x was)))

/-- A new record of the first member that has not completed keeps the others in
their places. -/
theorem split_list {f g : StrandId → Option (Strand P)} {z : StrandId}
    (named : ∀ s w, f s = some w → w.id = s) (was : f z = some x) (live : x.completed = false)
    (now : g z = some x') (live' : x'.completed = false) {ids : List StrandId} (nodup : ids.Nodup)
    (same : ∀ s ∈ ids, s ≠ z → g s = f s) (h : (ids.filterMap f).dropWhile (·.completed) = x :: later) :
    (ids.filterMap g).takeWhile (·.completed) = (ids.filterMap f).takeWhile (·.completed) ∧
      (ids.filterMap g).dropWhile (·.completed) = x' :: later := by
  obtain ⟨before, all, eqF, eqG⟩ := split_first named was live now nodup same h
  rw [eqF, eqG]
  simp only [List.takeWhile_append_of_pos all, List.dropWhile_append_of_pos all, List.takeWhile_cons,
    List.dropWhile_cons, live, live', Bool.false_eq_true, ↓reduceIte, and_self]

theorem ids_nodup (h : Runner c env J T L n os o x st k) : o.ids.Nodup := by
  obtain ⟨b, ids, wait, _⟩ := starter_at (state h) h.waiter h.listed h.look h.live h.taken
  have up := ids_ascend h.stage.all h.stage.reach h.stage.live h.look h.live h.taken
    (by rw [wait.starter]; exact wait.lookup) h.waiter.mode
  refine List.Pairwise.imp ?_ up
  rintro _ _ ⟨p, i, j, lt, rfl, rfl⟩ eq
  exact absurd (Lineage.sameEdge eq).2 (Nat.ne_of_lt lt)

theorem later_member (h : Runner c env J T L n os o x st k) (first : (o.split n).2 = x :: later)
    {w : Strand P} (hw : w ∈ later) :
    w.id ≠ x.id ∧ w.id ∈ o.ids ∧ n.strand? w.id = some w := by
  obtain ⟨listed, look⟩ := split_mem (o := o) (n := n) (x := w)
    (.inr (by rw [first]; exact List.mem_cons_of_mem _ hw))
  have apart : (o.ids.filterMap n.strand?).Pairwise fun a b => a.id ≠ b.id :=
    List.Pairwise.filterMap n.strand? (fun a b r v hv w hw => by
      rw [Lineage.foundId hv, Lineage.foundId hw]
      exact r) (ids_nodup h)
  have dropped := apart.sublist (List.dropWhile_sublist (·.completed))
  have eqs := first
  rw [split_eq] at eqs
  have cut : (o.ids.filterMap n.strand?).dropWhile (·.completed) = x :: later := eqs
  rw [cut] at dropped
  have ne := Ne.symm ((List.pairwise_cons.mp dropped).1 w hw)
  exact ⟨ne, listed, look⟩

theorem starter_other (h : Runner c env J T L n os o x st k) : o.site.starter.id ≠ x.id := by
  intro eq
  have look := h.known.look
  rw [eq, h.look] at look
  obtain ⟨t, _, control, _⟩ := h.position.control
  have run : x.mode = .run := control.2.2.2.2.2.1
  rw [Option.some.inj look, h.waiter.mode] at run
  cases run

/-- The members of the site after a step of the one that runs. -/
theorem split_after (h : Runner c env J T L n os o x st k) (first : (o.split n).2 = x :: later)
    (step : stepBy c (env.below (L + 1)) n x.id = some n') (now : n'.strand? x.id = some x')
    (active : x'.completed = false) :
    (o.split n').1 = (o.split n).1 ∧ (o.split n').2 = x' :: later := by
  rw [split_eq] at first
  rw [split_eq, split_eq]
  refine split_list (z := x.id) (fun s w look => Lineage.foundId look) h.look h.live now active (ids_nodup h)
    (fun s hs ne => ?_) first
  obtain ⟨w, look⟩ := h.site.ordered.2 s hs
  rw [look]
  exact record_kept h.stage.reach (show stepAt c (env.below (L + 1)) n (.strand x.id) = some n' from step) look ne

/-- What the reductions leave at the cells is the same after the step. -/
theorem reduced_after (h : Runner c env J T L n os o x st k) (mem : o ∈ os)
    (first : (o.split n).2 = x :: later) (step : stepBy c (env.below (L + 1)) n x.id = some n')
    (B : Matched c (env.below (L + 1)) o x.id n n' a₁) (now : n'.strand? x.id = some x')
    (active : x'.completed = false) {r : Machine P} (red : o.reduced n = some r) :
    ∃ r', o.reduced n' = some r' ∧ ∀ cl ∈ o.parts,
      StorePut.Agrees r.store r'.store (o.site.starter.reached cl.cell) := by
  refine h.known.reduced_like ?_ ?_ ?_ (alike h mem first step B) red
  · exact record_kept h.stage.reach (show stepAt c (env.below (L + 1)) n (.strand x.id) = some n' from step)
      h.known.look (starter_other h)
  · unfold ended
    rw [(split_after h first step now active).1]
  · intro cl hc act ha name root
    obtain ⟨z, hz, rfl⟩ := ended_mem ha
    exact cell_off h hc root hz (Lineage.self _)

/-- The site with the runs' new machines is open where the new copies can be
put into the cells. -/
theorem open_after (h : Runner c env J T L n os o x st k) (mem : o ∈ os)
    (first : (o.split n).2 = x :: later) (step : stepBy c (env.below (L + 1)) n x.id = some n')
    (B : Beside c (env.below (L + 1)) o x x' k n n' a₁ v₁ a v) (active : x'.completed = false)
    (fits : ∀ r, o.reduced n' = some r → ∀ X ∈ o.parts,
      (r.store.put (o.site.starter.reached X.cell) (v.store.get? (X.copy (x.id, 0)))).isSome = true) :
    ({ o with actual := a, varied := v, lowerWindows := none } : LevelSite P).OpenAt c env T L n' := by
  have step' : stepAt c (env.below (L + 1)) n (.strand x.id) = some n' := step
  have kept : ∀ {s w}, n.strand? s = some w → s ≠ x.id → n'.strand? s = some w :=
    fun look ne => record_kept h.stage.reach step' look ne
  have now := B.position.strand
  have id : x'.id = x.id := B.position.id
  obtain ⟨_, after⟩ := split_after h first step now active
  obtain ⟨rest, _, copies, r, legal, red, hold, alone, _, _, _⟩ := h.site.running x later first
  obtain ⟨r', red', same⟩ := reduced_after h mem first step B.matched now active red
  obtain ⟨st', look, idle, mode, frames⟩ := h.site.waiting
  have look' := kept look (starter_other h)
  refine ⟨by rw [← h.starts.1]; exact h.level, ⟨?_, ⟨st', look', idle, mode, frames⟩, fun w hw => ?_,
    h.site.children, ⟨h.site.ordered.1, fun z hz => ?_⟩, h.site.used, h.site.whole, fun X hX => ?_,
    fun X hX w hw out => ?_, ?_,
    LevelSite.initialWindows (o := { o with actual := a, varied := v, lowerWindows := none }) rfl⟩⟩
  · obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, path⟩ := h.site.launch
    exact ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, path.tail step'⟩
  · obtain rfl : st' = w := Option.some.inj (look'.symm.trans hw)
    exact h.site.reach st' look
  · by_cases here : z = x.id
    · exact ⟨x', here ▸ now⟩
    · obtain ⟨w, look⟩ := h.site.ordered.2 z hz
      exact ⟨w, kept look here⟩
  · have ends : ended o n' = ended o n := by
      unfold ended
      rw [(split_after h first step now active).1]
    have hX : X ∈ joinedParts n'.store (ended o n') 0 o.site.cells := hX
    rw [ends, joinedParts_congr (alike h mem first step B.matched).copy] at hX
    exact h.site.stored X hX
  · have done := (split_after h first step now active).1
    have ends : ended o n' = ended o n := by
      unfold ended
      rw [done]
    have hw : w ∈ (o.split n').1 := hw
    rw [done] at hw
    have same := (alike h mem first step B.matched).copy
    have out : X ∉ joinedParts n'.store (ended o n') 0 o.site.cells := out
    rw [ends, joinedParts_congr same] at out
    exact (FrameStep.get?_of_root (q := X.copy (w.id, 0))
      (same _ (List.mem_map.mpr ⟨w, hw, rfl⟩) X.index)).trans (h.site.idle X hX w hw out)
  · intro z later' first'
    have eq : z :: later' = x' :: later := first'.symm.trans after
    obtain ⟨rfl, rfl⟩ := List.cons.inj eq
    rw [id]
    refine ⟨rest, ⟨k, h.starts, B.position⟩, copies, r', legal, red', fun cl hc => ?_,
      alone.trans B.varied, B.goes.after.1, B.goes.after.2, fits r' red'⟩
    rw [hold cl hc]
    exact (same cl hc).1.2 _ (ov_covers_refl _)

end

end Kernel.SerialMemberRuns

namespace Kernel

open SerialSites SerialMember SerialMemberRuns in
theorem memberRunsExtend : MemberRunsExtend := by
  intro C P Q _ c env J T L m n n' os o x later y faithful run step
  obtain ⟨st, k, h⟩ := runner faithful run
  obtain ⟨_, a₁, v₁, a, v, goes, _, _⟩ := runs h run.first step
  obtain ⟨x', B⟩ := beside_of h run.first step goes
  exact ⟨x', a₁, v₁, a, v, B.position.strand,
    ⟨goes.matched, goes.beside, goes.cleaned, goes.after, goes.rested⟩, ⟨k, h.starts, B.position⟩, fun active fits =>
    open_after h run.listed run.first step B active fits⟩

end Kernel
