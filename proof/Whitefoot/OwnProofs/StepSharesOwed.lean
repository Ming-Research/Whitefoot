module

public import Whitefoot.OwnProofs.OwedDelivery
public import Whitefoot.OwnProofs.OwedRetire
public import Whitefoot.OwnProofs.SharesBound

/-!
# The shared targets across the steps a strand owes

After a scope exit or a close a strand owes releases, ends of life and the retirement of
its last activation, each a step of its own (`pendingHeadOrigin`). A release
consumes a root that holds no reference and that no reference a frame reads
selects (`ConsumeKeeps.RootUnheld`), so every frame keeps its targets
(`released_keep`), and so does the end of an activation a self-tail transfer
replaced (`replaced_keep`). The end of an object's life changes no store or delivers the state to a close's binding (`Delivery.delivery_shares`). The
release of a result no binding receives and the retirement of the last
activation run where the strand has no frame, and change only its own bindings
(`frameless_keep`).
-/

@[expose] public section


namespace Kernel
namespace StepShares

open SharesKept

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m m' m1 : Machine P} {s : StrandId}
  {st X : Strand P}

/-- A step that replaces one strand by one with its frames keeps every
strand's frames. -/
theorem same_stacks (hs : m.strand? s = some st) (id : X.id = s) (frames : X.frames = st.frames)
    (strands : m1.strands = m.strands) {e : List Effect} {t : StrandId} {o' : Strand P}
    (ho' : (commit (m1.setStrand X) e).strand? t = some o') :
    ∃ o, m.strand? t = some o ∧ o'.frames = o.frames := by
  obtain ⟨o, ho, eq⟩ := ConsumeKeeps.strand?_replace id strands ho'
  refine ⟨o, ho, ?_⟩
  by_cases own : t = s
  · rw [ite_eq_left own] at eq
    rw [own] at ho
    rw [eq, frames, Option.some.inj (hs.symm.trans ho)]
  · rw [ite_eq_right own] at eq
    rw [eq]

theorem released_ranges {d : Root} {a b : Store} (h : ConsumeKeeps.Released d a b)
    (wf : rangesWellFormed a = true) : rangesWellFormed b = true := by
  refine List.all_eq_true.mpr fun x hx => ?_
  rcases h.mem x hx with old | ⟨_, plain⟩
  · exact List.all_eq_true.mp wf x old
  · obtain ⟨r, v⟩ := x
    cases v with
    | owned _ => rfl
    | ref _ => rfl
    | range _ _ => cases plain

/-- A consumed root that held no reference takes none from an activation. -/
theorem released_refs {d : Root} {a b : Store} (h : ConsumeKeeps.Released d a b) (plain : ConsumeKeeps.NoRef d a)
    (act : ActId) : RefsKept a b act where
  keep n v ts root targets := by
    refine (h.root _ fun eq => ?_).trans root
    rw [eq] at root
    rw [plain v root] at targets
    cases targets
  back n v ts _ root targets := by
    refine (h.root _ fun eq => ?_).symm.trans root
    rw [eq] at root
    rw [h.noRef v root] at targets
    cases targets

omit [Code C P] in
/-- No reference a frame reads selects a root no frame reads. -/
theorem named_ne {d : Root} (unread : ConsumeKeeps.RootUnheld R m s d) {t : StrandId} {o : Strand P}
    (ho : m.strand? t = some o) {g : Frame P} (mem : g ∈ o.frames) {r : Root} (named : Named R m.store g r) :
    r ≠ d := by
  rintro same
  obtain ⟨x, held, ts, root, targets, sel, fn, j, b, a, point, body, state, reads⟩ := named
  obtain ⟨_, here⟩ := unread.unread t o ho g mem
  obtain ⟨_, _, holders, _⟩ := here fn j b a point body state
  have avoids : ConsumeKeeps.HeldAvoids d held := by
    obtain ⟨z, hz, valid, rfl⟩ := reads
    exact holders z hz valid held root
  obtain ⟨one, base⟩ := ConsumeKeeps.heldAvoids_roots avoids targets
  exact of_points (Z := fun r => r ≠ d) ⟨one, base⟩ sel same

/-- A step that keeps the roots the frames' references name and those
references, and leaves every strand its frames, keeps the shared targets. -/
theorem unread_keep (hfrom : R.StepFrom m s st m') {Z : Root → Prop} (same : StrandLocal.SameOn Z m.store m'.store)
    (ranges : rangesWellFormed m.store = true → rangesWellFormed m'.store = true)
    (stacks : ∀ t o', m'.strand? t = some o' → ∃ o, m.strand? t = some o ∧ o'.frames = o.frames)
    (reads : ∀ t o, m.strand? t = some o → ∀ g ∈ o.frames, RefsKept m.store m'.store g.act ∧
      StrandLocal.BindRead Z m.store m'.store g.act ∧ ∀ r, Named R m.store g r → Z r) : R.AllShare m' := by
  intro _ t o' ho' g mem'
  obtain ⟨o, ho, stack⟩ := stacks t o' ho'
  have reach := hfrom.1
  have live := live_of hfrom
  have mem : g ∈ o.frames := by rw [← stack]; exact mem'
  have wf := ranges_at live hfrom.2.1 ho mem
  obtain ⟨refs, _, away⟩ := reads t o ho g mem
  have types : R.rootTy o'.frames m'.store = R.rootTy o.frames m.store := by
    rw [stack]
    exact StrandLocal.stackRootTy_congr same _ fun g' hg' => (reads t o ho g' hg').2.1
  have keeps : Keeps R (R.val m g) m'.store o'.frames g :=
    Keeps.kept reach wf refs (fun r named => same.root r (away r named))
      (fun r _ _ => congrFun types r) (hfrom.2.2.2.2.1 live t o ho g mem)
  cases before : o.frames with
  | nil => rw [before] at mem; cases mem
  | cons f0 rest =>
    have after : o'.frames = f0 :: rest := stack.trans before
    refine keeps.land reach (ranges wf) (SharesKept.carried reach hfrom.carries hfrom.goes ho ho' before after rfl ?_)
    rw [before] at mem
    rcases List.mem_cons.mp mem with rfl | hg
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨hg, hg⟩

/-- A step that consumes a root no frame's references name, and leaves every
strand its frames, keeps the shared targets. -/
theorem released_keep (hfrom : R.StepFrom m s st m') {d : Root}
    (h : ConsumeKeeps.Released d m.store m'.store) (plain : ConsumeKeeps.NoRef d m.store)
    (stacks : ∀ t o', m'.strand? t = some o' → ∃ o, m.strand? t = some o ∧ o'.frames = o.frames)
    (unread : ConsumeKeeps.RootUnheld R m s d) : R.AllShare m' :=
  unread_keep hfrom h.sameOn (released_ranges h) stacks fun _ _ ho g mem =>
    ⟨released_refs h plain g.act, h.bindRead plain g.act, fun _ named => named_ne unread ho mem named⟩

/-- The end of an activation a self-tail transfer replaced keeps the shared
targets: no frame's reference names a binding of it [FN-10]. -/
theorem replaced_keep (hfrom : R.StepFrom m s st m') {a : ActId} (rep : ExitFacts.replaced R.order st.frames a)
    (own : R.order.home a.1 = s) (owed : Pending.drop a ∈ st.pending) (store : m'.store = m.store.dropActivation a)
    (stacks : ∀ t o', m'.strand? t = some o' → ∃ o, m.strand? t = some o ∧ o'.frames = o.frames) :
    R.AllShare m' := by
  have reach := hfrom.1
  have live := live_of hfrom
  have hs := hfrom.2.2.1
  have other : ∀ t o, m.strand? t = some o → ∀ g ∈ o.frames, g.act ≠ a := by
    intro t o ho g mem eq
    have id := (ExitHistory.frame_ids reach live (List.mem_of_find?_eq_some ho) g mem).trans (strand?_id ho)
    have same : t = s := by rw [← id, eq, own]
    rw [same] at ho
    rw [Option.some.inj (ho.symm.trans hs)] at mem
    exact rep.ne g mem eq
  have roots : ∀ r, (∀ y, r ≠ .binding a y) → m'.store.root? r = m.store.root? r := fun r ne => by
    rw [store]
    exact RootKept.dropActivation_same m.store a ne
  refine unread_keep hfrom (Z := fun r => ∀ y, r ≠ .binding a y) ⟨roots, fun b n hb => ?_⟩ (fun wf => ?_) stacks
    fun t o ho g mem => ?_
  · have ne : b ≠ a := by
      rintro rfl
      exact hb n rfl
    rw [store]
    show b ∈ m.store.acts.filter (· != a) ↔ _
    simp [ne]
  · rw [store]
    exact RootKept.dropActivation_ranges a wf
  · have kept : ∀ n y, Root.binding g.act n ≠ .binding a y := fun n y eq =>
      other t o ho g mem (Root.binding.inj eq).1
    refine ⟨.of_same fun n => roots _ (kept n), .of_all kept, fun r named y => ?_⟩
    have some_ : st.pending ≠ [] := by
      intro none_
      rw [none_] at owed
      cases owed
    exact named_ne (ConsumeKeeps.rootUnheld_replaced (p := ⟨.binding a y, []⟩) exitStackOrigins reach live hs some_
      rep own owed rfl) ho mem named

/-- A step of a strand with no frame, which changes only roots no other strand
reads, keeps the shared targets. -/
theorem frameless_keep (hfrom : R.StepFrom m s st m') (gone : st.frames = [])
    (stacks : ∀ t o', m'.strand? t = some o' → ∃ o, m.strand? t = some o ∧ o'.frames = o.frames)
    (ranges : rangesWellFormed m.store = true → rangesWellFormed m'.store = true)
    (same : ∀ t held r, t ≠ s → StrandLocal.Readable R.order.home t held r → m'.store.root? r = m.store.root? r) :
    R.AllShare m' := by
  intro _ t o' ho' g mem'
  obtain ⟨o, ho, stack⟩ := stacks t o' ho'
  have live := live_of hfrom
  have mem : g ∈ o.frames := by rw [← stack]; exact mem'
  have ne : t ≠ s := by
    intro eq
    rw [eq] at ho
    rw [Option.some.inj (ho.symm.trans hfrom.2.2.1), gone] at mem
    cases mem
  exact others_keep hfrom.1 hfrom.carries hfrom.goes live hfrom.2.1 hfrom.2.2.2.2.1 ho ho' stack
    (ranges (ranges_at live hfrom.2.1 ho mem)) (fun r reads => same t _ r ne reads) g mem'

/-- Every step a strand owes. -/
theorem _root_.Kernel.owedStepShares : OwedStepShares := by
  intro C P Ty _ _ R m m' s st hfrom due
  obtain ⟨reach, agree, hs, step, shares, _⟩ := id hfrom
  have live := live_of hfrom
  have sid : st.id = s := ExitOthers.strand_id hs
  cases hp : st.pending with
  | nil => exact absurd hp due
  | cons head tail =>
    have origin := pendingHeadOrigin C P Ty R m s st head tail reach live hs hp
    cases head with
    | endOfLife o r =>
      cases r with
      | some d => exact Delivery.delivery_shares hfrom hp
      | none =>
      obtain ⟨m1, pend, ends, eq⟩ := ConsumeKeeps.endOfLife_step_shape step hs hp
      obtain ⟨extends', _⟩ := ConsumeKeeps.endOfLife_shape ends
      have store : m'.store = m.store := by rw [eq]; exact extends'.store
      intro _ t o' ho' g mem'
      obtain ⟨o, ho, stack⟩ := same_stacks hs
        (show ({ st with steps := st.steps + 1, pending := pend ++ tail } : Strand P).id = s from sid) rfl
        extends'.strands (by rw [eq] at ho'; exact ho')
      have mem : g ∈ o.frames := by rw [← stack]; exact mem'
      exact others_keep reach hfrom.carries hfrom.goes live agree shares ho ho' stack
        (by rw [store]; exact ranges_at live agree ho mem) (fun r _ => by rw [store]) g mem'
    | release p walk =>
      obtain ⟨m1, pend, e, release, eq⟩ := ConsumeKeeps.release_step_shape step hs hp
      obtain ⟨store, put, extends', _⟩ := ConsumeKeeps.release_shape release
      have stored : m'.store = store := by rw [eq]; exact extends'.store
      have released : ConsumeKeeps.Released p.root m.store m'.store := by
        rw [stored]
        exact ConsumeKeeps.Released.of_put put
      have stacks : ∀ t o', m'.strand? t = some o' → ∃ o, m.strand? t = some o ∧ o'.frames = o.frames := by
        intro t o' ho'
        rw [eq] at ho'
        exact same_stacks hs
          (show ({ st with steps := st.steps + 1, pending := pend ++ tail } : Strand P).id = s from sid) rfl
          extends'.strands ho'
      rcases origin with ⟨k, o, place⟩ | ⟨f, callers, hfr, binding⟩ | ⟨a, gone, own, place, _⟩ | replaced
      · subst place
        obtain ⟨plain, unread⟩ := ConsumeKeeps.object_unheld exitStackOrigins stateRootsHeld awaitedStatesHeld reach live hs hp
        exact released_keep hfrom released plain stacks unread
      · have plain : ConsumeKeeps.NoRef p.root m.store := by
          by_cases whole : p.path = []
          · exact wholeBindingReleaseHoldsNoRef C P Ty R m s st f callers p walk tail reach live hs hp hfr
              binding whole
          · exact OwedBinding.noRef_of_part hfrom hp whole
        exact released_keep hfrom released plain stacks
          (ConsumeKeeps.rootUnheld_binding exitStackOrigins reach live hs (by rw [hp]; simp) hfr binding)
      · subst place
        refine frameless_keep hfrom gone stacks (released_ranges released) fun t held r ne reads => ?_
        refine released.root r ?_
        rintro rfl
        exact OwedRetire.own_unread own ne reads
      · have plain : ConsumeKeeps.NoRef p.root m.store :=
          replacedReleaseHoldsNoRef C P Ty R m s st p walk tail reach live hs hp replaced
        obtain ⟨a, x, rep, own, root, _, _, _, last⟩ := replaced
        have owed : Pending.drop a ∈ st.pending := by
          rw [hp]
          exact List.mem_cons_of_mem _ (List.mem_of_getLast? last)
        exact released_keep hfrom released plain stacks
          (ConsumeKeeps.rootUnheld_replaced exitStackOrigins reach live hs (by rw [hp]; simp) rep own owed root)
    | drop a =>
      obtain ⟨left, own, _⟩ := origin
      obtain ⟨X, e, id, frames, _, eq⟩ := OwedRetire.drop_step_shape step hs hp
      have strands : ((m.emit s (activationEnd m a)).dropActivation a).strands = m.strands :=
        (Machine.dropActivation_strands _ _).trans (Machine.emit_strands m s _)
      have stored : m'.store = m.store.dropActivation a := by
        rw [eq]
        show ((m.emit s (activationEnd m a)).dropActivation a).store = _
        rw [Machine.dropActivation_store, Machine.emit_store]
      have stacks : ∀ t o', m'.strand? t = some o' → ∃ o, m.strand? t = some o ∧ o'.frames = o.frames := by
        intro t o' ho'
        rw [eq] at ho'
        exact same_stacks hs id frames strands ho'
      rcases left with gone | rep
      case inr =>
        exact replaced_keep hfrom rep own (by rw [hp]; exact List.mem_cons_self) stored stacks
      refine frameless_keep hfrom gone stacks (fun wf => ?_) fun t held r ne reads => ?_
      · rw [stored]
        exact RootKept.dropActivation_ranges a wf
      · rw [stored]
        refine RootKept.dropActivation_same m.store a ?_
        rintro x rfl
        exact OwedRetire.own_unread own ne reads

end StepShares
end Kernel
