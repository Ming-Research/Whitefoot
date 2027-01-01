module

public import Whitefoot.ConcurrencyProof.SerialMemberStep
public import Whitefoot.ConcurrencyProof.JoinWrites
public import Whitefoot.ConcurrencyProof.MemberPending

/-!
# The step the running member owes, below

A member run alone owes a release only of a place its rows name, reached
through its redirects, or of an object (`queued_along`), so a copy it releases
is one of the site's. Then a release of the run `LevelSite.varied` and the
starter's below empty places that hold the same (`memberPendingLowers`). The
cleanup of an object is of a root that no cell is in, for a cell's object is
held by a strand that waits (`memberCleanupLowers`).
-/

@[expose] public section


namespace Kernel.SerialMemberOwed

open SerialSites SerialMember SerialMemberStart SerialMemberPlaces SerialMemberTwin SerialMemberStep

/-! ## The releases a member owes -/

section solo
variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q} {den : Denotes Q}
  {T : CellDomain} {m start u u' : Machine P} {z : StrandId} {k : MemberKey} {t : Strand P}

/-- A release the strand owes under a copy of `z` is of a place that names no
copy, as the strand reaches it. -/
def Queued (z : StrandId) (t : Strand P) : Prop :=
  ∀ p w, Pending.release p w ∈ t.pending → p.root.copyOf z →
    ∃ q : Place, q.outsideCopies = true ∧ p = q.redirectBy t.redirect

theorem queued_step (F : ReplaySides.SoloFacts c env J V den k u z) (quiet : ReplayCleanup.Quiet z u)
    (look : u.strand? z = some t) (ok : ReplayControl.ChildRecord z t) (mode : t.mode = .run)
    (Q : Queued z t) (step : stepBy c env.solo u z = some u') :
    ∃ t', u'.strand? z = some t' ∧ Queued z t' := by
  have tid : t.id = z := ReplaySteps.foundId look
  obtain ⟨n', e, raw, done⟩ := ReplayControl.soloStepBy step
  obtain ⟨hend, ⟨t₀, look₀, active⟩, room⟩ := stepStrand_next_shape raw
  obtain rfl : t = t₀ := Option.some.inj (look.symm.trans look₀)
  cases hp : t.pending with
  | cons p ps =>
    subst done
    rw [stepStrand_pending hend look active room hp] at raw
    have tail : ∀ q w, Pending.release q w ∈ ps → q.root.copyOf z →
        ∃ q' : Place, q'.outsideCopies = true ∧ q = q'.redirectBy t.redirect :=
      fun q w mem => Q q w (by rw [hp]; exact List.mem_cons_of_mem _ mem)
    have set : ∀ X : Strand P, n'.strands = Strands.setL u.strands X → X.id = t.id → Queued z X →
        ∃ t', (commit n' e).strand? z = some t' ∧ Queued z t' :=
      fun X eq id q => ⟨X, ReplaySteps.found look (id.trans tid) eq, q⟩
    cases p with
    | release q walk =>
      obtain ⟨_, pend, _, _, eq, ends, _⟩ := PendingStep.releasedStep raw
      refine set _ eq rfl fun p' w' mem copy => ?_
      rcases List.mem_append.mp mem with new | old
      · obtain ⟨_, eq⟩ := ends _ new
        cases eq
      · exact tail p' w' old copy
    | endOfLife d r =>
      have calm := quiet t look _ (by rw [hp]; exact List.mem_cons_self)
      cases r with
      | some r => simp [ReplayOwed.calm] at calm
      | none =>
        simp only [pendingStep] at raw
        split at raw
        · rename_i v qs ends
          cases raw
          obtain ⟨_, same, ob, walk, _, rfl⟩ := JoinWrites.lifeLog (W := fun _ => True) ends
          refine set _ (congrArg (Strands.setL · _) same) rfl fun p' w' mem copy => ?_
          rcases List.mem_append.mp mem with new | old
          · cases List.mem_singleton.mp new
            cases kind : ob.kind <;> rw [kind] at copy <;> exact copy.elim
          · exact tail p' w' old copy
        · cases raw
    | drop a =>
      exact set _ (PendingStep.dropStrands raw (ok.frames active)) rfl tail
  | nil =>
    obtain ⟨f, fs, hfr⟩ := List.exists_cons_of_ne_nil (ok.frames active)
    obtain ⟨store, evs, ctl, stamp, windows, m₂, e₂, rowT, ctlT, rfl⟩ := ReplaySteps.rowNextWith step look hp mode hfr
    obtain ⟨waits, -, -, noEnd⟩ := F.rows t f fs store evs ctl look mode hp hfr rowT
    have names : ctl.outsideCopies = true :=
      own_execRow_finishes _ (JoinWrites.checkedControl _) (F.names t f fs store evs ctl look mode hp hfr rowT)
    have place : ∀ p ∈ ctl.places, p.outsideCopies = true := fun p mem =>
      List.all_eq_true.mp (Bool.and_eq_true_iff.mp names).1 p (List.mem_append_left _ mem)
    have set : ∀ X : Strand P,
        m₂.strands = Strands.setL (u.afterStampedRow t.id store evs stamp).strands X → X.id = t.id →
        Queued z X → ∃ t', (commit m₂ e₂).strand? z = some t' ∧ Queued z t' :=
      fun X eq id q => ⟨X, ReplaySteps.found look (id.trans tid)
        (by rw [ReplaySteps.stamped_strands] at eq; exact eq), q⟩
    have none : ∀ X : Strand P, X.pending = [] → Queued z X := by
      intro X empty p w mem
      rw [empty] at mem
      cases mem
    have go : ∀ E, ReplayEffects.controlEffect f ((u.afterStampedRow t.id store evs stamp).counts f.origin) ctl =
        some E → (∀ x ∈ E.rel, x.1.outsideCopies = true) →
        ∃ t', (commit m₂ e₂).strand? z = some t' ∧ Queued z t' := by
      intro E shape named
      obtain ⟨strands, _⟩ := ReplayEffects.local_moves (fun _ _ => rfl) shape ctlT
      refine set _ strands rfl fun p w mem _ => ?_
      rcases List.mem_append.mp mem with front | drops
      · rcases List.mem_append.mp front with old | new
        · have old : Pending.release p w ∈ t.pending := old
          rw [hp] at old
          cases old
        · obtain ⟨x, hx, eq⟩ := List.mem_map.mp new
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
          cases eq
          exact ⟨r.1, named r hr, congrArg r.1.redirectBy (ReplayPlaces.redirectOf t)⟩
      · obtain ⟨_, _, eq⟩ := List.mem_map.mp drops
        cases eq
    have free : ∀ x ∈ ([] : List (Place × (Owned → List ObjId))), x.1.outsideCopies = true :=
      fun _ h => (List.not_mem_nil h).elim
    cases ctl
    case goto next => exact go _ rfl free
    case call entry args dests resume => exact go _ rfl free
    case overlap members cells next => exact go _ rfl free
    case create kind walk value dest next => exact go _ rfl free
    case share x dest next => exact go _ rfl free
    case input dest next => exact go _ rfl free
    case tail entry args rel =>
      exact go _ rfl fun x hx => place _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
    case scopeExit ends rel next =>
      exact go _ rfl fun x hx => place _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
    case host fn args waiting dest writes next =>
      cases waiting
      · exact go _ rfl free
      · exact absurd waits (by simp [Control.waits])
    case ret results =>
      cases fs with
      | nil =>
        obtain ⟨⟨_, strands⟩, _⟩ := ReplayEffects.ret_last ctlT ok.member (by
          show t.id.isEmpty = false
          rw [tid]
          cases z with
          | nil => exact absurd rfl F.nonroot
          | cons _ _ => rfl)
        exact set _ strands rfl (none _ hp)
      | cons g gs =>
        obtain ⟨_, strands, _⟩ := ReplayEffects.ret_cons ctlT rfl ok.member
        exact set _ strands rfl (none _ hp)
    case atomicEnd next => exact absurd rfl (noEnd next)
    all_goals exact absurd waits (by simp [Control.waits])

theorem queued_along (mf : MemberFacts c env J V den T m) (live : m.ended = none)
    (birth : MemberStart c env m z k start)
    (mode : ∀ w, StepsAlone c env.solo z (fun _ => True) start w → ∀ t, w.strand? z = some t → t.mode = .run) :
    ∀ {w : Machine P}, StepsAlone c env.solo z (fun _ => True) u w →
      StepsAlone c env.solo z (fun _ => True) start u → ∀ t, u.strand? z = some t → Queued z t →
      ∃ t', w.strand? z = some t' ∧ Queued z t' := by
  intro w path
  induction path with
  | refl => exact fun _ t look q => ⟨t, look, q⟩
  | step a b _ _ move _ ih =>
    intro before t look q
    obtain ⟨t', look', q'⟩ := queued_step (ReplaySides.soloFacts mf birth live before)
      (PendingStep.soloQuiet mf live birth before) look (PendingStep.soloRecord birth before look)
      (mode _ before t look) q move
    exact ih (ReplayControl.snoc before trivial move) t' look' q'

end solo

/-! ## The running member's -/

section running
variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {T : CellDomain} {L : Nat}
  {m n n' a₁ : Machine P} {os : List (LevelSite P)} {o : LevelSite P} {x y st t : Strand P} {later : List (Strand P)}
  {k : MemberKey}

theorem queued (h : Runner c env J T L n os o x st k) (look : o.actual.strand? x.id = some t) :
    Queued x.id t := by
  obtain ⟨_, _, mf⟩ := SerialMemberStart.facts h
  have live := h.stage.live
  obtain ⟨_, s, reached, step, _, absent, mem, taken⟩ := id h.position.birth
  obtain ⟨t₀, look₀, empty⟩ := Birth.bornIdle (src := .strand s) reached step mem absent taken
  obtain ⟨t', look', q⟩ := queued_along mf live h.position.birth
    (fun w path => PlaceSource.soloRunning h.site.launch h.starts
      (fun u path => (ReplaySides.soloFacts mf h.position.birth live path).rows) path)
    h.position.alone (.refl _) t₀ look₀ (by
      intro p w mem
      rw [empty] at mem
      cases mem)
  obtain rfl := Option.some.inj (look.symm.trans look')
  exact q

/-- Below the member's record, the two runs owe a program place first where the
member does. -/
theorem owes_too (control : MemberControl n o.actual x t) {owed : Pending} {rest : List Pending}
    (owes : x.pending = owed :: rest) (program : owed.programPlace n = true) :
    ∃ tail, t.pending = owed :: tail ∧ owed.programPlace o.actual = true := by
  obtain ⟨_, _, _, queue, head, _⟩ := control
  rw [owes] at queue
  obtain ⟨ts, eq, _⟩ := PendingStep.sameHead queue program head
  exact ⟨ts, eq, head _ (by rw [eq]; rfl)⟩

/-- An object with a cell in it lives and counts a handle. -/
theorem cell_counted (h : Runner c env J T L n os o x st k) {q : LevelSite P} (hq : q ∈ os)
    {cl : CellPart} (hc : cl ∈ q.parts) :
    (∃ act name, (q.site.starter.reached cl.cell).root = .binding act name) ∨
      ∃ i ob, (q.site.starter.reached cl.cell).root = .state i ∧ n.obj? i = some ob ∧ ob.live = true ∧
        ob.handles ≠ 0 := by
  obtain ⟨_, _, mf⟩ := SerialMemberStart.facts h
  obtain ⟨w, wq, _⟩ := h.stage.waiter hq
  rcases wq.cell_root cl hc with found | ⟨i, root, held⟩
  · exact .inl found
  · have mem := List.mem_of_find?_eq_some wq.look
    have point := (Ordinary.onPath mf (Ordinary.advances mf h.stage.live)).point n ⟨mf.reached, .refl _⟩
    obtain ⟨ob, look, alive⟩ := point.live w mem wq.live i held
    obtain ⟨r, hr, own⟩ := point.holders w mem wq.live i held
    exact .inr ⟨i, ob, root, look, alive,
      PendingStep.holderHandle (mf.faithful.counted n ⟨mf.reached, .refl _⟩) hr own look alive⟩

theorem cleanup_same (same : ∀ i, m.obj? i = n.obj? i) (p : Place) : m.cleanupObject? p = n.cleanupObject? p := by
  unfold Machine.cleanupObject?
  simp only [same]

/-- What the running member releases as the program's holds the same below as
in the run `varied`, whose release takes the ordered effects of the member's. -/
theorem release_known (h : Runner c env J T L n os o x st k) (b : Between c env J T L m n n os) (mem : o ∈ os)
    (first : (o.split n).2 = x :: later)
    (layer : x.redirect = (((List.range o.site.cells.length).zip o.site.cells).map fun (i, cl) =>
      (cl.places, copyPlace (x.id, 0) i)) ++ o.site.starter.reach.redirect)
    {p : Place} {walk : Owned → List ObjId} {rest : List Pending} (owes : x.pending = .release p walk :: rest)
    (program : (Pending.release p walk).programPlace n = true)
    {eN : List Effect} (raw : stepStrand c (env.below (L + 1)) n x.id = .next n' eN) (listed : o.Holds c env n'.touches) :
    SerialBeside.Lands o.site o.parts x.id p ∧ PlaceProjects m.store (o.site.onStack x.id p) o.varied.store p ∧
      o.varied.store.placeExists p = true ∧ (∃ alone, o.varied.store.put p none = some alone) ∧
      SerialEffects.ofOwed o.varied.store (.release p walk) = SerialEffects.ofOwed n.store (.release p walk) := by
  obtain ⟨_, _, mf⟩ := SerialMemberStart.facts h
  have live := h.stage.live
  obtain ⟨t, lookA, control, _⟩ := h.position.control
  obtain ⟨ts, owesT, programT⟩ := owes_too control owes program
  have F := ReplaySides.soloFacts mf h.position.birth live h.position.alone
  have active : t.completed = false := control.2.1.symm.trans h.live
  have memT : Pending.release p walk ∈ t.pending := by rw [owesT]; exact List.mem_cons_self
  obtain ⟨nn, e, hstep, step⟩ := ReplayCleanup.owedExists F.live lookA active owesT F.defined
  obtain ⟨held, _, get, put, _, _, adds⟩ := PendingStep.releasedStep hstep
  obtain ⟨ev, inStep, a, kind, eq⟩ := PendingStep.consumed (src := .strand x.id) F.frame step get put adds
  have storage := PendingStep.releaseStorage (F.inv.owes t (List.mem_of_find?_eq_some lookA)) memT programT
  obtain ⟨v₁, stepV, tw, access, invV, _⟩ := twin_step h first step
  obtain ⟨i, le, found⟩ : ∃ i, o.actual.trace.size ≤ i ∧ (commit nn e).trace[i]? = some ev := by
    have inStep : ev ∈ (commit nn e).trace.toList.drop o.actual.trace.size := inStep
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp inStep
    rw [List.getElem?_drop, Array.getElem?_toList] at hj
    exact ⟨_, Nat.le_add_right _ _, hj⟩
  obtain ⟨site, loc, apart⟩ := event_places h step access le found kind
  rw [← eq] at site loc apart
  have touched : p ∈ n'.touches := by
    obtain ⟨hend, _, full⟩ := stepStrand_next_shape raw
    rw [stepStrand_pending hend h.look h.live full owes] at raw
    have invN := FrameStep.inv_reaches h.stage.reach (FrameStep.inv_start c)
    have stepN : stepAt c (env.below (L + 1)).solo n (.strand x.id) = some (commit n' eN) := by
      show stepBy c (env.below (L + 1)).solo n x.id = _
      unfold stepBy
      rw [stepStrand_pending hend h.look h.live (ReplayControl.soloRoom _ n) owes, raw]
      simp only [ReplayControl.soloTurn, ↓reduceIte]
    obtain ⟨_, _, getN, putN, _, _, addsN⟩ := PendingStep.releasedStep raw
    obtain ⟨ev', inN, a', kind', eq'⟩ := PendingStep.consumed invN stepN getN putN addsN
    rw [eq']
    exact Machine.touches_access (n := n') (List.mem_of_mem_drop inN) kind'
  have site := SerialMemberTwin.held_at h listed site touched
  have agree := (memberPlacesStable C P Q c (env.below (L + 1)) J _ _ T n mf x.id k x h.taken.1 h.taken.2 live
    h.live).1 o.site.start o.actual h.position p
    ⟨t, lookA, storage, .inr ⟨_, step, .inl ⟨ev, inStep, a, kind, eq⟩⟩⟩
  have copies : p.root.copyOf x.id → ∃ i, i < o.site.cells.length ∧ p.root = (copyPlace (x.id, 0) i).root := by
    intro copy
    obtain ⟨q, plain, eq⟩ := queued h lookA p walk memT copy
    have through : t.redirect = x.reach.redirect := by
      rw [control.2.2.1, ReplayPlaces.redirectOf]
    rw [through] at eq
    rw [eq] at copy ⊢
    exact copy_under h layer plain copy
  obtain ⟨nV, _, hstepV, doneV⟩ : ∃ nv ev, pendingStep o.varied
      { t with steps := t.steps + 1, pending := ts } (.release p walk) = .next nv ev ∧ v₁ = commit nv ev := by
    obtain ⟨nv, ev, raw, done⟩ := ReplayControl.soloStepBy stepV
    obtain ⟨hend, _, room⟩ := stepStrand_next_shape raw
    rw [stepStrand_pending hend (h.twin.strand.trans lookA) active room owesT] at raw
    exact ⟨nv, ev, raw, done⟩
  obtain ⟨_, _, getV, putV, _⟩ := PendingStep.releasedStep hstepV
  have there := StorePut.existsOfGet invV.bound getV
  refine ⟨⟨site, copies⟩, same_at h b mem first site copies ?_ loc ?_ apart (fun _ => agree), there, ⟨_, putV⟩, ?_⟩
  · intro act name root
    have live := ((PlaceFrame.exists_iff _ _).mp there).1
    rw [root] at live
    exact List.contains_iff_mem.mp live
  · intro j root
    unfold MemberStorage at storage
    rw [root] at storage
    rw [control.2.2.1]
    exact storage
  · have after : nV.trace = nn.trace := by
      have eq := tw.trace
      rw [doneV] at eq
      exact eq
    have same := SerialEffects.same_effects (StepCounts.owed F.frame.record hstep)
      (StepCounts.owed invV.record hstepV) h.twin.trace after
    rw [SerialEffects.effects_owed hstep, SerialEffects.effects_owed hstepV] at same
    exact same.trans (SerialEffects.owed_same (agree.2 _ (ov_covers_refl _)).symm)

/-- The place the starter releases as the program's is no object's root to clean
up. -/
theorem release_program (h : Runner c env J T L n os o x st k) (mem : o ∈ os)
    (same : ∀ i, m.obj? i = n.obj? i) {p : Place} {walk : Owned → List ObjId}
    (site : ReplayKeep.OnSite o.site (· ∈ o.parts) x.id p) (program : (Pending.release p walk).programPlace n = true) :
    m.cleanupObject? (o.site.onStack x.id p) = none := by
  rcases ReplayKeep.placeCases h.waiter.inside site with ⟨cl, _, hc, _, stack⟩ | ⟨_, stack⟩
  · cases clean : m.cleanupObject? (o.site.onStack x.id p) with
    | none => rfl
    | some d =>
      exfalso
      obtain ⟨ob, look, dead, _, place⟩ := ReplayCleanup.cleanup_some clean
      rw [stack] at place
      have root : (o.site.starter.reached cl.cell).root = ob.kind.root d := congrArg Place.root place
      rcases cell_counted h mem hc with ⟨act, name, eq⟩ | ⟨j, ob', eq, look', alive, _⟩
      · rw [root] at eq
        cases kind : ob.kind <;> rw [kind] at eq <;> cases eq
      · rw [root] at eq
        cases kind : ob.kind <;> rw [kind] at eq <;> cases eq
        rw [same, look'] at look
        cases look
        rw [alive] at dead
        cases dead
  · rw [stack, cleanup_same same]
    exact Option.isNone_iff_eq_none.mp program

/-- The object whose cleanup the member owes has no cell in it, and its roots
are the same below. -/
theorem cleaned_root (h : Runner c env J T L n os o x st k) (b : Between c env J T L m n n os) {d : ObjId} {ob : Obj}
    (look : n.obj? d = some ob) (none_ : ob.live = false ∨ ob.handles = 0) {r : Root}
    (root : r = .state d ∨ r = .frozen d ∨ r = .word d) :
    (∀ q ∈ os, ¬ q.region r) ∧ m.store.root? r = n.store.root? r := by
  have off : ∀ q ∈ os, ¬ q.region r := by
    intro q hq reg
    have target : q.targets r := by
      rcases root with rfl | rfl | rfl <;> exact reg
    obtain ⟨cl, hc, eq⟩ := target
    rcases cell_counted h hq hc with ⟨act, name, eq'⟩ | ⟨i, ob', eq', look', alive, count⟩
    · rw [eq] at eq'
      rcases root with rfl | rfl | rfl <;> cases eq'
    · rw [eq] at eq'
      rcases root with rfl | rfl | rfl <;> cases eq'
      rw [look] at look'
      cases look'
      rcases none_ with dead | zero
      · rw [alive] at dead
        cases dead
      · exact count zero
  exact ⟨off, b.holds.roots r off⟩

end running

end Kernel.SerialMemberOwed

namespace Kernel

open SerialSites SerialMember SerialMemberStart SerialMemberTwin SerialMemberOwed in
theorem memberPendingLowers : MemberPendingLowers := by
  intro C P Q _ c env J T L m n n' os o x later y owed rest e faithful run owes program step holds
  obtain ⟨st, k, h⟩ := runner faithful run
  have b := running_between faithful run
  obtain ⟨⟨_, _, _, _, layer⟩, _⟩ := memberStands C P Q c env J T L m n os o x later y faithful run
  obtain ⟨t, lookA, control, _⟩ := h.position.control
  obtain ⟨ts, owesT, _⟩ := owes_too control owes program
  have start := beside_start h b run.listed run.first
  refine ⟨⟨t, ts, h.twin.strand.trans lookA, owesT⟩, ?_, ?_⟩
  · rintro p walk rfl
    obtain ⟨lands, same, there, ⟨alone, put⟩, _⟩ :=
      release_known h b run.listed run.first layer owes program step holds
    have below := (ReplayRows.projects_iff.mp same)
    have thereM : m.store.placeExists (o.site.onStack x.id p) = true := below.1.trans there
    obtain ⟨store, putM⟩ : ∃ store, m.store.put (o.site.onStack x.id p) none = some store :=
      StorePut.putDefined (x := none) thereM (fun _ no => by cases no)
    exact ⟨release_program h run.listed run.pair.related.shared.objects lands.1 program, below.2, alone, store, put,
      putM, start.put (near h) (fun _ no => (List.not_mem_nil no).elim)
        (x := { kind := .consume, place := p }) lands rfl there thereM put putM⟩
  · rintro a rfl
    have own : a ∈ x.activations := by
      rw [activations_held, owes]
      simp [StrandOrigins.heldOf, StrandOrigins.dropsOf]
    obtain ⟨acts, roots⟩ := start.own a own
    refine ⟨acts, fun name plain => roots name fun copy => ?_⟩
    rw [copy.2] at plain
    cases plain

open SerialSites SerialMember SerialMemberStart SerialMemberOwed in
theorem memberCleanupLowers : MemberCleanupLowers := by
  intro C P Q _ c env J T L m n os o x later y owed rest d faithful run owes which
  obtain ⟨st, k, h⟩ := runner faithful run
  have b := running_between faithful run
  obtain ⟨_, _, mf⟩ := SerialMemberStart.facts h
  have shared := run.pair.related.shared
  have object : ∃ ob, n.obj? d = some ob ∧ (ob.live = false ∨ ob.handles = 0) ∧
      owed.onStack o.site x.id = owed := by
    rcases which with ⟨r, rfl⟩ | ⟨p, walk, rfl, clean⟩
    · obtain ⟨x', look', member⟩ := h.waiter.present _ h.listed
      cases Option.some.inj (h.look.symm.trans look')
      have res := mf.resources n ⟨mf.reached, .refl _⟩ x (List.mem_of_find?_eq_some h.look) member
      unfold MemberResources at res
      rw [owes] at res
      obtain ⟨_, _, ob, _, look, _, zero, _⟩ := res
      exact ⟨ob, look, .inr zero, rfl⟩
    · obtain ⟨ob, look, dead, _, rfl⟩ := ReplayCleanup.cleanup_some clean
      refine ⟨ob, look, .inl dead, congrArg (Pending.release · walk) (ReplayKeep.onStack_off _ _ fun j _ eq => ?_)⟩
      cases kind : ob.kind <;> rw [kind] at eq <;> cases eq
  obtain ⟨ob, look, none_, same⟩ := object
  exact ⟨same, shared.objects d, shared.walks d, fun r root => cleaned_root h b look none_ root⟩

end Kernel
