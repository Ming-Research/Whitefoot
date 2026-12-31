module

public import Whitefoot.ConcurrencyProof.SerialMemberPlaces
public import Whitefoot.ConcurrencyProof.SerialControl
public import Whitefoot.ConcurrencyProof.JoinChildLocal
public import Whitefoot.ConcurrencyProof.JoinAvailable
public import Whitefoot.ConcurrencyProof.MemberPlaces
public import Whitefoot.ConcurrencyProof.ReplayAccess
public import Whitefoot.ConcurrencyProof.MemberTakes

/-!
# One step of the two runs of the running member

`twin_step`: a step of the run from the launch is a step of the run
`LevelSite.varied`, and the two machines after it are compared by
`MemberSite.Contributions` again. So the two steps make the same events, and
what is known of each event of the run from the launch (`event_facts`) holds of
each access of the row `varied` runs.
-/

@[expose] public section


namespace Kernel.SerialMemberTwin

open SerialSites SerialMember SerialMemberStart

/-! ## What a row's accesses are -/

section row
variable {P : Type}

/-- Each access of a row is defined in a store with the activations the row
starts with. -/
theorem row_defined {r : StrandReach} {row : Row P} {s t : Store} {evs : List RowEvent} {ctl : Control P}
    (ok : execRow r row s [] = .ok t evs ctl) :
    ∀ a ∈ RowEvent.accesses evs, ∃ (s₀ : Store) (hs : List ObjId), a.defined s₀ hs = true ∧ s₀.acts = s.acts := by
  refine (execRow_induction r row s t evs ctl ok
    (fun s' acc => s'.acts = s.acts ∧ ∀ a ∈ RowEvent.accesses acc,
      ∃ (s₀ : Store) (hs : List ObjId), a.defined s₀ hs = true ∧ s₀.acts = s.acts) ⟨rfl, ?_⟩ ?_).2
  · intro a ha
    simp [RowEvent.accesses] at ha
  · intro row' s' acc a added next t' _ adv _ before
    have add : RowEvent.accesses (acc ++ added) = RowEvent.accesses acc ++ [a] := by
      rw [← adv.one_access]
      simp [RowEvent.accesses]
    have here : (∃ hs, a.defined s' hs = true) ∧ t'.acts = s'.acts := by
      cases adv with
      | read _ defined _ => exact ⟨⟨_, defined⟩, rfl⟩
      | consume _ defined _ put => exact ⟨⟨_, defined⟩, FrameStep.put_acts put⟩
      | write _ defined put => exact ⟨⟨_, defined⟩, FrameStep.put_acts put⟩
      | claim _ defined _ _ put =>
        refine ⟨⟨_, defined⟩, ?_⟩
        split at put
        · cases put
          rfl
        · exact FrameStep.put_acts put
    refine ⟨here.2.trans before.1, ?_⟩
    rw [add]
    intro a' mem
    rcases List.mem_append.mp mem with old | last
    · exact before.2 a' old
    · rw [List.mem_singleton.mp last]
      obtain ⟨⟨hs, defined⟩, _⟩ := here
      exact ⟨s', hs, defined, before.1⟩

/-- An access of an immutable value reads it, and one of a word reads or
claims it. -/
theorem kind_shape {a : Access} {s : Store} {hs : List ObjId} (defined : a.defined s hs = true) :
    (∀ j, a.place.root = .frozen j → a.kind = .read) ∧
      ∀ j, a.place.root = .word j → a.kind = .read ∨ a.claim = true := by
  have admitted := (Bool.and_eq_true_iff.mp defined).2
  unfold Access.admitted at admitted
  constructor
  · intro j root
    rw [root] at admitted
    simpa using admitted
  · intro j root
    rw [root] at admitted
    rcases Bool.or_eq_true_iff.mp admitted with read | claim
    · exact .inl (by simpa using read)
    · exact .inr (Bool.and_eq_true_iff.mp claim).2

/-- Each access of a checked row is at a place the row names, which is no copy,
as the strand reaches it. -/
theorem row_plain {r : StrandReach} (row : Row P) :
    ∀ (s s' : Store) (acc evs : List RowEvent) (ctl : Control P),
      execRow r row.checkCopyNames s acc = .ok s' evs ctl →
      (∀ a ∈ RowEvent.accesses acc, ∃ p : Place, p.outsideCopies = true ∧ a.place = p.redirectBy r.redirect) →
      ∀ a ∈ RowEvent.accesses evs, ∃ p : Place, p.outsideCopies = true ∧ a.place = p.redirectBy r.redirect := by
  have grow : ∀ {acc added : List RowEvent} {x : Access}, RowEvent.accesses added = [x] →
      (∃ p : Place, p.outsideCopies = true ∧ x.place = p.redirectBy r.redirect) →
      (∀ a ∈ RowEvent.accesses acc, ∃ p : Place, p.outsideCopies = true ∧ a.place = p.redirectBy r.redirect) →
      ∀ a ∈ RowEvent.accesses (acc ++ added),
        ∃ p : Place, p.outsideCopies = true ∧ a.place = p.redirectBy r.redirect := by
    intro acc added x one here old a ha
    rw [ChildEvents.accesses_append, one] at ha
    rcases List.mem_append.mp ha with h | h
    · exact old a h
    · rw [List.mem_singleton.mp h]
      exact here
  induction row with
  | outside why =>
    intro s s' acc evs ctl run
    simp [Row.checkCopyNames, execRow] at run
  | finish c =>
    intro s s' acc evs ctl run old
    simp only [Row.checkCopyNames] at run
    split at run
    · simp only [execRow, RowResult.ok.injEq] at run
      obtain ⟨_, rfl, _⟩ := run
      exact old
    · simp [execRow] at run
  | read p k ih =>
    intro s s' acc evs ctl run old
    simp only [Row.checkCopyNames] at run
    split at run
    case isFalse => simp [execRow] at run
    rename_i plain
    rw [execRow] at run
    split at run <;> try contradiction
    exact ih _ _ _ _ _ _ run (grow (ChildWrites.accesses_single _ _) ⟨p, plain, rfl⟩ old)
  | consume p k mark ih =>
    intro s s' acc evs ctl run old
    simp only [Row.checkCopyNames] at run
    split at run
    case isFalse => simp [execRow] at run
    rename_i plain
    rw [execRow] at run
    split at run <;> try contradiction
    exact ih _ _ _ _ _ _ run (grow (ChildWrites.accesses_single _ _) ⟨p, plain, rfl⟩ old)
  | write p v next ih =>
    intro s s' acc evs ctl run old
    simp only [Row.checkCopyNames] at run
    split at run
    case isFalse => simp [execRow] at run
    rename_i names
    rw [execRow] at run
    split at run <;> try contradiction
    exact ih _ _ _ _ _ run (grow (ChildWrites.accesses_ofWrite _ _ _)
      ⟨p, (Bool.and_eq_true_iff.mp names).1, rfl⟩ old)
  | claim p update k ih =>
    intro s s' acc evs ctl run old
    simp only [Row.checkCopyNames] at run
    split at run
    case isFalse => simp [execRow] at run
    rename_i plain
    rw [execRow] at run
    split at run <;> try contradiction
    split at run
    · exact ih _ _ _ _ _ _ run (grow (ChildWrites.accesses_single _ _) ⟨p, plain, rfl⟩ old)
    · split at run <;> try contradiction
      exact ih _ _ _ _ _ _ run (grow (ChildWrites.accesses_single _ _) ⟨p, plain, rfl⟩ old)

/-- One row from two stores that agree at the places it accesses ends in the
same control and makes the same events. -/
theorem row_same (b : MemberSite P) {r : StrandReach} {row : Row P} {s t s' t' : Store}
    {evs₁ evs₂ : List RowEvent} {ctl₁ ctl₂ : Control P}
    (left : execRow r row.checkCopyNames s [] = .ok s' evs₁ ctl₁) (right : execRow r row t [] = .ok t' evs₂ ctl₂)
    (same : ∀ x ∈ RowEvent.accesses evs₁, PlaceAgrees s t x.place) : ctl₁ = ctl₂ ∧ evs₁ = evs₂ := by
  have run := SerialMemberRow.rowExact (b := { b with cells := [] }) (z := []) (r₁ := r) (r₂ := r)
    (log := RowEvent.accesses evs₁) (R := fun _ s t => ∀ y ∈ RowEvent.accesses evs₁, PlaceAgrees s t y.place)
    (fun _ _ => rfl) (fun x hx _ _ _ rel => (rel x hx).2 _ (ov_covers_refl _)) (fun _ _ _ _ _ rel => rel)
    (fun _ _ _ _ _ _ _ _ _ rel es et _ ps pt y hy => StorePut.agreesPut (rel y hy) ps pt es et)
    row _ _ _ _ [] [] _ _ _ _ left right (fun _ h => h) rfl same
  have still : evs₁.map (RowEvent.onStack { b with cells := [] } []) = evs₁ := by
    refine (List.map_congr_left (g := id) fun e _ => ?_).trans (List.map_id _)
    cases e <;> rfl
  exact ⟨run.1, (run.2.2.trans still).symm⟩

end row

/-! ## One step of a run alone -/

section solo
variable {C P : Type} [Code C P] {c : C} {env : Env} {u u' v w : Machine P} {z : StrandId} {t : Strand P}
  {f : Frame P} {fs : List (Frame P)}

theorem one_step (ne : z ≠ []) (inv : FrameStep.Inv v) (look : v.strand? z = some t)
    (ok : ReplayControl.ChildRecord z t) (step : stepBy c env.solo v z = some w) :
    ∃ t', w.strand? z = some t' ∧ ReplayControl.ChildRecord z t' ∧ t'.steps = t.steps + 1 ∧
      FrameStep.Inv w := by
  obtain ⟨t', look', ok'⟩ := ReplayControl.childStep look ok step
  have open' : w.ended = none := member_unended (env := env.solo) step look ok.member ne
  exact ⟨t', look', ok', (SerialJoins.own_counted inv step look look').2.2.resolve_left fun h => h open',
    (FrameStep.stepAt_rel (src := .strand z) inv step).now⟩

/-- A step of a run alone that is a row: the row, its control, and each access
of the row among the events of the step. -/
theorem row_events (inv : FrameStep.Inv u) (step : stepBy c env.solo u z = some u')
    (look : u.strand? z = some t) (active : t.completed = false) (hp : t.pending = [])
    (modeT : t.mode = .run) (hfr : t.frames = f :: fs) :
    ∃ store evs ctl m₂ e, execRow t.reach (Code.rowAt c f.point f.act) u.store [] = .ok store evs ctl ∧
      applyControl env.solo (ReplaySteps.rowMachine u t.id store evs) { t with steps := t.steps + 1 } f fs ctl
        (RowEvent.accesses evs) (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) =
        .next m₂ e ∧ u' = commit m₂ e ∧
      ∀ y ∈ RowEvent.accesses evs, ∃ i ev, u.trace.size ≤ i ∧ u'.trace[i]? = some ev ∧ ev.kind = .access y := by
  obtain ⟨store, evs, ctl, m₂, e, rowT, ctlT, eqU⟩ := ReplaySteps.rowNext step look hp modeT hfr
  have relU : FrameStep.Rel z u (ReplaySteps.rowMachine u t.id store evs) :=
    FrameStep.Rel.row (FrameStep.Rel.refl inv) rowT
  have tid : t.id = z := ReplaySteps.foundId look
  have toEnd : (ReplaySteps.rowMachine u t.id store evs).trace.toList <+: u'.trace.toList := by
    have lookM : (ReplaySteps.rowMachine u t.id store evs).strand? z = some t :=
      (ReplayControl.strand?_congr (ReplaySteps.rowMachine_strands u t.id store evs) z).trans look
    have originM : (ReplaySteps.rowMachine u t.id store evs).originOf z = f.origin := by
      rw [ChildWrites.found_origin lookM]
      unfold Strand.origin
      rw [hfr]
    have R := (FrameStep.frameWalk c env.solo z).controls (FrameStep.Rel.refl relU.now) lookM hfr ctlT tid
      hp rfl originM rfl modeT rfl (fun _ hall => own_execRow_finishes _ hall rowT) active
      rfl rfl (fun _ => rfl) hp modeT rfl
    rw [eqU]
    exact R.trace
  exact ⟨store, evs, ctl, m₂, e, rowT, ctlT, eqU, ReplayAccess.rowSeen inv.record toEnd⟩

/-- The kind of the control a member's row ends in, read from the machine its
step leaves. -/
theorem row_kind {store : Store} {evs : List RowEvent} {ctl : Control P} {m₂ : Machine P} {accs : List Access}
    {eff e : List Effect} {y : Strand P} (look : u.strand? z = some t) (ne : z ≠ [])
    (member : t.member = true) (modeT : t.mode = .run) (hfr : t.frames = f :: fs)
    (raw : applyControl env.solo (ReplaySteps.rowMachine u t.id store evs) { t with steps := t.steps + 1 } f fs
      ctl accs eff = .next m₂ e) (done : u' = commit m₂ e) (now : u'.strand? z = some y) :
    ctl.serialKind = SerialControl.kindOf u u' f.origin (fs.length + 1) y := by
  have tid : t.id = z := ReplaySteps.foundId look
  have here : (ReplaySteps.rowMachine u t.id store evs).strand? t.id = some t :=
    (ReplayControl.strand?_congr (ReplaySteps.rowMachine_strands u t.id store evs) t.id).trans
      (by rw [tid]; exact look)
  have named : t.id.isEmpty = false := by
    rw [tid]
    cases z with
    | nil => exact absurd rfl ne
    | cons _ _ => rfl
  have after : m₂.strand? t.id = some y := by
    rw [done] at now
    rw [tid]
    exact now
  have read := SerialControl.kind_read (env := env.solo) (st := { t with steps := t.steps + 1 })
    (fun _ _ => rfl) here member named modeT hfr raw after
  refine read.trans (SerialControl.kind_same (ReplaySteps.rowMachine_counts _ _ _ _ _) ?_)
  rw [done]
  rfl

end solo

section twins
variable {C P : Type} [Code C P] {c : C} {env : Env} {T : CellDomain} {n a a₁ v : Machine P}
  {b : MemberSite P} {z : StrandId} {k : MemberKey} {copies : Store}

/-- A step of a member's run alone from its launch is one of the run compared
with it from other copies. -/
theorem twin_next (sound : b.Contributions c env T) (occ : b.Occurs c env n) (starts : b.Starts z k)
    (legal : b.CopyStarts T z copies) (path : StepsAlone c env.solo z (fun _ => True) b.start a)
    (alone : StepsAlone c env.solo z (fun _ => True) { b.start with store := copies } v)
    (record : v.strand? z = a.strand? z) (step : stepBy c env.solo a z = some a₁) :
    ∃ v₁, stepBy c env.solo v z = some v₁ ∧ Twin z a₁ v₁ ∧ CopyAccesses b z a₁ ∧ FrameStep.Inv v ∧
      CopyNamesApart c v z := by
  have ne := member_nonroot starts
  have more := ChildLocal.snoc path step
  obtain ⟨w, pathW, tw, access⟩ := partner sound starts legal more
  obtain ⟨⟨t₀, look₀, ok₀⟩, _⟩ := born occ starts
  have inv₀ := copies_inv occ starts legal
  have invA := inv_along path (ReplayCleanup.birthSafe (member_start occ starts)).2
  have invV := inv_along alone inv₀
  obtain ⟨t, lookA, ok⟩ := ReplayControl.childAlong path t₀ look₀ ok₀
  obtain ⟨t', look', _, one, _⟩ := one_step ne invA lookA ok step
  have lookV : v.strand? z = some t := record.trans lookA
  have lookW : w.strand? z = some t' := tw.strand.trans look'
  have names : CopyNamesApart c v z := by
    obtain ⟨_, own, pairs⟩ := sound z k starts.2.2.2.2.2.2 starts.2.2.2.2.2.1
    exact (pairs copies b.start.store legal own v alone).1.1
  rcases ReplaySides.soloComparable alone pathW with ahead | behind
  · cases ahead with
    | refl =>
      rw [lookV] at lookW
      rw [Option.some.inj lookW] at one
      omega
    | step _ mid _ _ move rest =>
      obtain ⟨tm, lookM, okM, oneM, invM⟩ := one_step ne invV lookV ok move
      obtain ⟨t'', look'', count⟩ := solo_counts ne rest invM tm lookM okM
      rw [lookW] at look''
      obtain rfl := Option.some.inj look''
      rcases count with rfl | lt
      · exact ⟨_, move, tw, access, invV, names⟩
      · omega
  · exfalso
    obtain ⟨t₂, look₂, ok₂⟩ := ReplayControl.childAlong pathW t₀ look₀ ok₀
    rw [lookW] at look₂
    obtain rfl := Option.some.inj look₂
    obtain ⟨t'', look'', count⟩ := solo_counts ne behind (inv_along pathW inv₀) t' lookW ok₂
    rw [lookV] at look''
    obtain rfl := Option.some.inj look''
    rcases count with rfl | lt
    · rw [lookV] at lookW
      rw [Option.some.inj lookW] at one
      omega
    · omega

/-- What the two runs owe next is of one kind. -/
theorem owing_same (tw : Twin z a v) (h : a.OwesCleanup z) : v.OwesCleanup z := by
  obtain ⟨t, x, ys, look, owes, no⟩ := h
  exact ⟨t, x, ys, tw.strand.trans look, owes, (congrFun (program_same tw.objects) x).trans no⟩

end twins

/-! ## The running member's step -/

section running
variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {T : CellDomain} {L : Nat}
  {m n n' a₁ : Machine P} {os : List (LevelSite P)} {o : LevelSite P} {x y st t : Strand P} {later : List (Strand P)}
  {k : MemberKey}

/-- A step of the run from the launch is one of the run `varied`, and the runs
after it are compared again. -/
theorem twin_step (h : Runner c env J T L n os o x st k) (first : (o.split n).2 = x :: later)
    (step : stepBy c (env.below (L + 1)).solo o.actual x.id = some a₁) :
    ∃ v₁, stepBy c (env.below (L + 1)).solo o.varied x.id = some v₁ ∧ Twin x.id a₁ v₁ ∧
      CopyAccesses o.site x.id a₁ ∧ FrameStep.Inv o.varied ∧ CopyNamesApart c o.varied x.id := by
  obtain ⟨_, ⟨k', starts, pos⟩, copies, r, legal, _, _, alone, record, _⟩ := h.site.running x later first
  obtain ⟨_, _, mf⟩ := SerialMemberStart.facts h
  have occ := h.site.launch
  exact twin_next (mf.sites o.site occ).2 occ starts legal pos.alone alone record step

/-- Where an event of the member's step accesses a place: it keeps off the
cells and is under the copy of no part but one the join may combine, it is the member's as a context tells them apart, and it is in no other
member of the site. -/
theorem event_places (h : Runner c env J T L n os o x st k)
    (step : stepBy c (env.below (L + 1)).solo o.actual x.id = some a₁) (access : CopyAccesses o.site x.id a₁)
    {i : Nat} {e : Event} {a : Access} (le : o.actual.trace.size ≤ i) (found : a₁.trace[i]? = some e)
    (kind : e.kind = .access a) :
    ReplayKeep.OnSite o.site (o.site.Uses c env) x.id a.place ∧ Ordinary.Local n x.id a.place ∧
      ∀ act name, a.place.root = .binding act name → ¬ x.id <+: act.1 → ∀ z ∈ o.ids, ¬ z <+: act.1 := by
  obtain ⟨_, _, mf⟩ := SerialMemberStart.facts h
  have occ := h.site.launch
  have birth := h.position.birth
  have live := h.stage.live
  have solo := fun u path => ReplaySides.soloFacts (x := u) mf birth live path
  have more := ChildLocal.snoc h.position.alone step
  have F := solo a₁ more
  have Z := solo o.site.start (.refl _)
  have rows : ∀ u, StepsAlone c (env.below (L + 1)).solo x.id (fun _ => True) o.site.start u →
      SoloRow c (env.below (L + 1)) u x.id := fun u path => (solo u path).rows
  have grown : o.site.start.trace.size ≤ o.actual.trace.size := by
    have pre := (ReplaySides.grows h.position.alone Z.frame).length_le
    simpa using pre
  have inDrop : ∀ {j : Nat}, j ≤ i → e ∈ a₁.trace.toList.drop j := by
    intro j hj
    refine List.mem_iff_getElem?.mpr ⟨i - j, ?_⟩
    rw [List.getElem?_drop, Nat.add_sub_cancel' hj, Array.getElem?_toList]
    exact found
  obtain ⟨t, lookA, control, _⟩ := h.position.control
  have ok := PendingStep.soloRecord birth h.position.alone lookA
  obtain ⟨f, fs, framesT⟩ := List.exists_cons_of_ne_nil (ok.frames (control.2.1.symm.trans h.live))
  refine ⟨access.used h.starts more (inDrop (Nat.le_trans grown le)) kind, ?_, ?_⟩
  · have pre : Reaches c (env.below (L + 1)) (Machine.start c) o.site.start :=
      occ.1.tail (s := .strand o.site.starter.id) occ.2.2.2.2.2.2.2.1
    obtain ⟨state₀, compat⟩ := ChildLocal.launchState mf live n (fun _ ctx => ctx) pre occ.2.2.2.2.2.2.2.2
    have clear : ∀ w, IsContext n w → ¬ x.id <+: w := by
      rintro w ⟨d, hd, free⟩ under
      have eq := SerialMemberPlaces.nothing_below h ⟨d, hd⟩ under
      rw [eq] at hd
      obtain ⟨x', hx', member⟩ := h.waiter.present _ h.listed
      cases Option.some.inj (hx'.symm.trans hd)
      rw [member] at free
      cases free
    have inv₀ : ChildLocal.Inv n x.id o.site.start o.site.start := by
      refine ⟨state₀, fun _ hx => .inl hx, ?_, ⟨[], by simp, by simp⟩⟩
      intro w hw id
      have look := state₀.index.lookup w hw
      rw [id] at look
      exact PlaceSource.soloRunning occ h.starts rows (.refl _) w look
    obtain ⟨tail, eq, each⟩ := (ChildLocal.walk mf birth Z.proved ⟨clear, compat⟩ (.refl _) more F.live inv₀).trace
    rcases ReplaySides.traceAt eq found with ⟨lt, _⟩ | ⟨_, mem⟩
    · omega
    · exact each e mem a kind
  · intro act name root out z hz sub
    have origin : x.id <+: e.origin := by
      obtain ⟨ks, eq⟩ := PlaceSource.soloStepEvents occ h.starts rows h.position.alone step
      rcases ReplaySides.traceAt eq found with ⟨lt, _⟩ | ⟨_, mem⟩
      · omega
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
        show x.id <+: o.actual.originOf x.id
        rw [ChildWrites.found_origin lookA]
        unfold Strand.origin
        rw [framesT]
        exact (ok.origins f (by rw [framesT]; exact List.mem_cons_self)).1
    have program : a₁.objectReleaseAt i = false :=
      Ordinary.notCleanup found kind (by rw [root]; trivial) (fun j eq => by rw [root] at eq; cases eq)
    have keeps := PlaceSource.soloMembers occ h.starts more
    have own : ∀ {w : StrandId}, w <+: act.1 → OwnRoot w a.place.root := by
      intro w hw
      rw [root]
      exact List.isPrefixOf_iff_prefix.mpr hw
    obtain ⟨k', starts⟩ := (h.site.children z).mp hz
    rcases F.cover i e a found origin kind program x.id k (keeps _ h.starts.2.2.2.2.2.2) h.starts.2.2.1
      (Lineage.self _) with mine | ⟨apart, _⟩
    · rw [root] at mine
      exact out (List.isPrefixOf_iff_prefix.mp mine)
    · exact apart z k' (keeps _ starts.2.2.2.2.2.2) (starts.1.trans h.starts.1.symm)
        (by rw [starts.2.1, h.starts.2.1, starts.1, h.starts.1]) (own sub)

/-- What is known of a place an event of the member's step accesses, where the
access is of a kind a row makes. -/
theorem event_facts (h : Runner c env J T L n os o x st k) {f : Frame P} {fs : List (Frame P)}
    (frames : x.frames = f :: fs) (lookA : o.actual.strand? x.id = some t) (control : MemberControl n o.actual x t)
    (step : stepBy c (env.below (L + 1)).solo o.actual x.id = some a₁) (access : CopyAccesses o.site x.id a₁)
    {storeA : Store} {evsA : List RowEvent} {ctlA : Control P}
    (rowA : execRow t.reach (Code.rowAt c f.point f.act) o.actual.store [] = .ok storeA evsA ctlA)
    (needs : ∀ b ∈ RowEvent.accesses evsA, MemberNeeds c (env.below (L + 1)) o.actual x.id b.place)
    {i : Nat} {e : Event} {a : Access} (le : o.actual.trace.size ≤ i) (found : a₁.trace[i]? = some e)
    (kind : e.kind = .access a) (frozen : ∀ j, a.place.root = .frozen j → a.kind = .read)
    (word : ∀ j, a.place.root = .word j → a.kind = .read ∨ a.claim = true)
    (held : ∀ j, a.place.root = .state j → j ∈ x.reach.holding) :
    ReplayKeep.OnSite o.site (o.site.Uses c env) x.id a.place ∧ Ordinary.Local n x.id a.place ∧
      (∀ act name, a.place.root = .binding act name → ¬ x.id <+: act.1 → ∀ z ∈ o.ids, ¬ z <+: act.1) ∧
      PlaceAgrees n.store o.actual.store a.place := by
  obtain ⟨site, loc, apart⟩ := event_places h step access le found kind
  refine ⟨site, loc, apart, ?_⟩
  obtain ⟨_, _, mf⟩ := SerialMemberStart.facts h
  have live := h.stage.live
  have A := ReplaySides.soloFacts mf h.position.birth live h.position.alone
  obtain ⟨framesE, _, reach, _, _, _, modeT, _⟩ := id control
  have framesT : t.frames = f :: fs := framesE.symm.trans frames
  have inDrop : e ∈ a₁.trace.toList.drop o.actual.trace.size := by
    refine List.mem_iff_getElem?.mpr ⟨i - o.actual.trace.size, ?_⟩
    rw [List.getElem?_drop, Nat.add_sub_cancel' le, Array.getElem?_toList]
    exact found
  have needed : MemberNeeds c (env.below (L + 1)) o.actual x.id a.place := by
    have inStep : e ∈ stepEvents o.actual a₁ := inDrop
    have made : MemberStorage o.actual t a.place → MemberNeeds c (env.below (L + 1)) o.actual x.id a.place :=
      fun storage => ⟨t, lookA, storage, .inr ⟨a₁, step, .inl ⟨e, inStep, a, kind, rfl⟩⟩⟩
    obtain ⟨t', look', es, eq, each⟩ := ReplaySides.stepKinds
      (fun w hw => by
        obtain rfl := Option.some.inj (lookA.symm.trans hw)
        exact modeT) A.rows step
    obtain rfl := Option.some.inj (lookA.symm.trans look')
    rcases ReplaySides.traceAt eq found with ⟨lt, _⟩ | ⟨_, mem⟩
    · omega
    · have what := each e mem
      rw [kind] at what
      rcases what with quiet | ⟨b, g, gs, store, evs, ctl, _, frames', row', eqK, mem⟩
      · have calm := Bool.and_eq_true_iff.mp (show (a.kind != .read && !a.claim) = true from quiet)
        refine made ?_
        unfold MemberStorage
        cases root : a.place.root with
        | binding _ _ => trivial
        | constant _ => trivial
        | state j =>
          show j ∈ t.reach.holding
          rw [← reach]
          exact held j root
        | frozen j =>
          have read := frozen j root
          rw [read] at calm
          exact absurd calm.1 (by decide)
        | word j =>
          rcases word j root with read | claim
          · rw [read] at calm
            exact absurd calm.1 (by decide)
          · rw [claim] at calm
            exact absurd calm.2 (by decide)
      · cases eqK
        obtain ⟨rfl, _⟩ := List.cons.inj (frames'.symm.trans framesT)
        have same := row'.symm.trans rowA
        injection same with _ eqE _
        rw [eqE] at mem
        exact needs a mem
  exact (memberPlacesStable C P Q c (env.below (L + 1)) J _ _ T n mf x.id k x h.taken.1 h.taken.2 live h.live).1
    o.site.start o.actual h.position a.place needed

/-- A place the member's row names is under a copy only where the redirects of
the member's own site send it there. -/
theorem copy_under (h : Runner c env J T L n os o x st k)
    (layer : x.redirect = (((List.range o.site.cells.length).zip o.site.cells).map fun (i, cl) =>
      (cl.places, copyPlace (x.id, 0) i)) ++ o.site.starter.reach.redirect) {p : Place}
    (plain : p.outsideCopies = true) (copy : (p.redirectBy x.reach.redirect).root.copyOf x.id) :
    ∃ i, i < o.site.cells.length ∧ (p.redirectBy x.reach.redirect).root = (copyPlace (x.id, 0) i).root := by
  rw [ReplayPlaces.redirectOf, layer] at copy ⊢
  cases own : (((List.range o.site.cells.length).zip o.site.cells).map fun (i, cl) =>
      (cl.places, copyPlace (x.id, 0) i)).find? (fun (x, _) => x.covers p) with
  | some d =>
    obtain ⟨cell, target⟩ := d
    obtain ⟨i, hi, eq⟩ := ReplayPlaces.layerCells o.site x.id _ (List.mem_of_find?_eq_some own)
    obtain ⟨_, rfl⟩ := Prod.mk.inj eq
    rw [ReplayPlaces.redirectBy_hit own]
    exact ⟨i, hi, rfl⟩
  | none =>
    exfalso
    rw [ReplayPlaces.redirectBy_miss own] at copy
    cases outer : o.site.starter.reach.redirect.find? (fun (x, _) => x.covers p) with
    | some d =>
      obtain ⟨cell, target⟩ := d
      have eq := ReplayPlaces.redirectBy_hit (B := []) outer
      rw [List.append_nil] at eq
      rw [eq] at copy
      have sound := (state h).get h.waiter.look
      have mem : (cell, target) ∈ st.redirect := by
        rw [← ReplayPlaces.redirectOf, h.waiter.redirect]
        exact List.mem_of_find?_eq_some outer
      have loc := sound.redirects _ mem
      have copy : target.root.copyOf x.id := copy
      cases root : target.root with
      | binding a name =>
        rw [root] at copy
        obtain ⟨rfl, _⟩ := copy
        obtain ⟨i, edge⟩ := h.waiter.members _ h.listed
        have le := Lineage.lengthLe (Lineage.chain (loc (x.id, 0) name root) (state h |>.get h.waiter.look).owner.under)
        have le : x.id.length ≤ st.origin.length := le
        rw [edge] at le
        simp at le <;> omega
      | _ =>
        rw [root] at copy
        exact copy
    | none =>
      have eq := ReplayPlaces.redirectBy_miss (B := []) outer
      rw [List.append_nil] at eq
      rw [eq] at copy
      have copy : p.root.copyOf x.id := copy
      unfold Place.outsideCopies at plain
      cases root : p.root with
      | binding a name =>
        rw [root] at copy plain
        have no : (!name.startsWith copyPrefix) = true := plain
        rw [copy.2] at no
        cases no
      | _ =>
        rw [root] at copy
        exact copy

/-- Where the member's row and that of the run from the launch end in the same
events and control, the step of the run accesses no place the member's own step
does not, whether or not the inputs give the member its turn. -/
theorem row_touches (h : Runner c env J T L n os o x st k) {f : Frame P} {fs : List (Frame P)}
    (frames : x.frames = f :: fs) {above storeA : Store} {evs : List RowEvent} {ctl : Control P}
    {accs accs' : List Access} {eff eff' e eA : List Effect} {mA : Machine P}
    (up : applyControl (env.below (L + 1)) (ReplaySteps.rowMachine n x.id above evs)
      { x with steps := x.steps + 1 } f fs ctl accs eff = .next n' e)
    (lookA : o.actual.strand? x.id = some t) (control : MemberControl n o.actual x t)
    (ctlA : applyControl (env.below (L + 1)).solo (ReplaySteps.rowMachine o.actual t.id storeA evs)
      { t with steps := t.steps + 1 } f fs ctl accs' eff' = .next mA eA)
    (now : ctl.waits = false) (notEnd : ∀ i, ctl ≠ .atomicEnd i) :
    ∀ ev ∈ stepEvents o.actual (commit mA eA), ∀ a, ev.kind = .access a → a.place ∈ n'.touches := by
  obtain ⟨_, _, mf⟩ := SerialMemberStart.facts h
  obtain ⟨_, _, reach, _, _, _, _, _, memberX, memberT, toX, toT⟩ := control
  have solo := ReplaySides.soloFacts mf h.position.birth h.stage.live h.position.alone
  have named : t.id.isEmpty = false := by
    rw [ReplaySteps.foundId lookA]
    exact List.isEmpty_eq_false_iff.mpr solo.nonroot
  have namedX : x.id.isEmpty = false := List.isEmpty_eq_false_iff.mpr solo.nonroot
  have origin : x.id <+: f.origin := by
    have own := ((state h).get h.look).owner.under
    unfold Strand.origin at own
    rw [frames] at own
    exact own
  have deep : ∀ i, (env.below (L + 1)).overlap f.origin i = false := by
    intro i
    obtain ⟨j, edge⟩ := h.waiter.members _ h.listed
    have le := Lineage.lengthLe origin
    rw [edge, List.length_append, h.waiter.level, List.length_singleton] at le
    show (env.overlap f.origin i && decide (f.origin.length < L + 1)) = false
    rw [decide_eq_false (Nat.not_lt.mpr le), Bool.and_false]
  rw [MemberRowControl.asOrdered fun _ _ _ _ => deep _] at up
  have recordN := (FrameStep.inv_reaches h.stage.reach (FrameStep.inv_start c)).record
  have recordA := solo.frame.record
  have recordR : (ReplaySteps.rowMachine n x.id above evs).record = true := by
    unfold ReplaySteps.rowMachine
    rw [Machine.noteClaims_record, Machine.emit_record]
    exact recordN
  have counts : (ReplaySteps.rowMachine o.actual t.id storeA evs).counts f.origin =
      (ReplaySteps.rowMachine n x.id above evs).counts f.origin := by
    rw [ReplaySteps.rowMachine_counts, ReplaySteps.rowMachine_counts]
    exact (h.position.counts _ origin).symm
  have reached : ({ t with steps := t.steps + 1 } : Strand P).reached =
      ({ x with steps := x.steps + 1 } : Strand P).reached :=
    funext fun p => congrArg (fun r : StrandReach => p.redirectBy r.redirect) reach.symm
  have shown := MemberTakes.control_shown recordR now up
  have fits : ∀ p ∈ MemberTakes.written (env.below (L + 1)).solo f fs ({ t with steps := t.steps + 1 } : Strand P).reached
      ((ReplaySteps.rowMachine o.actual t.id storeA evs).counts f.origin) ctl,
      MemberTakes.Seen (ReplaySteps.rowMachine n x.id above evs) n' p := by
    rw [reached, counts]
    intro p mem
    rcases shown p mem with ⟨_, seen⟩ | ⟨seen, _⟩ <;> exact seen
  have log := MemberTakes.control_log (s := { t with steps := t.steps + 1 })
    (W := MemberTakes.Seen (ReplaySteps.rowMachine n x.id above evs) n')
    (fun _ _ => rfl) now notEnd memberT toT named fits ctlA
  obtain ⟨ys, eq, _⟩ := MemberTakes.control_log (s := { x with steps := x.steps + 1 }) (W := fun _ => True)
    (fun _ _ => rfl) now notEnd memberX toX namedX (fun _ _ => trivial) up
  have follows := MemberTakes.one_follows (e := eA) (e₂ := e) recordA recordN log ⟨ys, eq.symm⟩
  intro ev he a kind
  obtain ⟨ev', he', a', kind', same, _⟩ := follows ev he a kind
  rw [← same]
  exact Machine.touches_access (n := n') (List.mem_of_mem_drop he') kind'

/-- An access under a part's copy at a place among those the site is compared at
is under that of a part it is compared at. -/
theorem held_at (h : Runner c env J T L n os o x st k) {ps : List Place} (held : o.Holds c env ps) {p : Place}
    (site : ReplayKeep.OnSite o.site (o.site.Uses c (env.below (L + 1))) x.id p) (listed : p ∈ ps) :
    ReplayKeep.OnSite o.site (· ∈ o.parts) x.id p :=
  held_onSite site h.listed (held.mono fun q hq => by
    rw [List.mem_singleton.mp hq]
    exact listed)

end running

end Kernel.SerialMemberTwin
