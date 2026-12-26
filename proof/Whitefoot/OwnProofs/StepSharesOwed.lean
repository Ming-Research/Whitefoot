import Whitefoot.OwnProofs.OwedDelivery
import Whitefoot.OwnProofs.OwedRetire
import Whitefoot.OwnProofs.SharesBound

/-!
# The shared targets across the steps a strand owes

After a scope exit or a close a strand owes releases, ends of life and the retirement of
its last activation, each a step of its own (`pendingHeadOrigin`). A release
consumes a root that holds no reference and that no reference a frame reads
selects (`ConsumeKeeps.RootUnheld`), so every frame keeps its targets
(`released_keep`). The end of an object's life changes no store, or delivers the
object's state to a close's binding (`Delivery.delivery_shares`). The release of
a result no binding receives and the retirement run where the strand has no
frame, and change only its own bindings (`frameless_keep`).
-/

namespace Kernel
namespace StepShares

open SharesKept

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m m' m1 : Machine P} {s : StrandId}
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

/-- A step that consumes a root no frame's references name, and leaves every
strand its frames, keeps the shared targets. -/
theorem released_keep (hfrom : R.StepFrom m s st m') {d : Root}
    (h : ConsumeKeeps.Released d m.store m'.store) (plain : ConsumeKeeps.NoRef d m.store)
    (stacks : ∀ t o', m'.strand? t = some o' → ∃ o, m.strand? t = some o ∧ o'.frames = o.frames)
    (unread : ConsumeKeeps.RootUnheld R m s d) : R.AllShare m' := by
  intro _ t o' ho' g mem'
  obtain ⟨o, ho, stack⟩ := stacks t o' ho'
  have reach := hfrom.1
  have live := live_of hfrom
  have mem : g ∈ o.frames := by rw [← stack]; exact mem'
  have wf := ranges_at live hfrom.2.1 ho mem
  have wf' : rangesWellFormed m'.store = true := released_ranges h wf
  have away : ∀ r, Named R m.store g r → r ≠ d := by
    rintro r ⟨x, held, ts, root, targets, sel, fn, j, b, a, point, body, state, reads⟩ same
    obtain ⟨_, _, here⟩ := unread.unread t o ho g mem
    obtain ⟨_, _, temps, holders, _⟩ := here fn j b a point body state
    have avoids : ConsumeKeeps.HeldAvoids d held := by
      rcases reads with ⟨z, hz, valid, rfl⟩ | ⟨i, y, t, param, rfl⟩
      · exact holders z hz valid held root
      · exact temps i y t param held root
    obtain ⟨one, base⟩ := ConsumeKeeps.heldAvoids_roots avoids targets
    exact of_points (Z := fun r => r ≠ d) ⟨one, base⟩ sel same
  have types : R.rootTy o'.frames m'.store = R.rootTy o.frames m.store := by
    rw [stack]
    exact StrandLocal.stackRootTy_congr h.sameOn _ fun g' _ => h.bindRead plain g'.act
  have keeps : Keeps R (R.val m g) m'.store o'.frames g :=
    Keeps.kept reach wf (released_refs h plain g.act) (fun r named => h.root r (away r named))
      (fun r _ _ => congrFun types r) (hfrom.2.2.2.2.1 live t o ho g mem)
  cases before : o.frames with
  | nil => rw [before] at mem; cases mem
  | cons f0 rest =>
    have after : o'.frames = f0 :: rest := stack.trans before
    refine keeps.land reach wf' (SharesKept.carried reach hfrom.2.2.2.1 ho ho' before after rfl ?_)
    rw [before] at mem
    rcases List.mem_cons.mp mem with rfl | hg
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨hg, hg⟩

/-- A step of a strand with no frame, which changes only roots no other strand
reads, keeps the shared targets. -/
theorem frameless_keep (hfrom : R.StepFrom m s st m') (gone : st.frames = [])
    (stacks : ∀ t o', m'.strand? t = some o' → ∃ o, m.strand? t = some o ∧ o'.frames = o.frames)
    (ranges : rangesWellFormed m.store = true → rangesWellFormed m'.store = true)
    (same : ∀ t held r, t ≠ s → StrandLocal.Readable t held r → m'.store.root? r = m.store.root? r) :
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
  exact others_keep hfrom.1 hfrom.2.2.2.1 live hfrom.2.1 hfrom.2.2.2.2.1 ho ho' stack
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
      exact others_keep reach step live agree shares ho ho' stack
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
      rcases origin with ⟨k, o, place⟩ | ⟨f, callers, hfr, binding⟩ | ⟨a, gone, own, place, _⟩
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
    | drop a =>
      obtain ⟨gone, own, _⟩ := origin
      obtain ⟨X, e, id, frames, eq⟩ := OwedRetire.drop_step_shape step hs hp
      have strands : ((m.emit s (activationEnd m a)).dropActivation a).strands = m.strands :=
        (Machine.dropActivation_strands _ _).trans (Machine.emit_strands m s _)
      have stored : m'.store = m.store.dropActivation a := by
        rw [eq]
        show ((m.emit s (activationEnd m a)).dropActivation a).store = _
        rw [Machine.dropActivation_store, Machine.emit_store]
      refine frameless_keep hfrom gone (fun t o' ho' => ?_) (fun wf => ?_) fun t held r ne reads => ?_
      · rw [eq] at ho'
        exact same_stacks hs id frames strands ho'
      · rw [stored]
        exact RootKept.dropActivation_ranges a wf
      · rw [stored]
        refine RootKept.dropActivation_same m.store a ?_
        rintro x rfl
        exact OwedRetire.own_unread own ne reads

end StepShares
end Kernel
