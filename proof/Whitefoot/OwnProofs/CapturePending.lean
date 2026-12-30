import Whitefoot.OwnProofs.CaptureOther
import Whitefoot.OwnProofs.StepSharesOwed

/-! # Paths across the cleanup queue -/

namespace Kernel.CaptureArrival

open SharesKept StepShares

variable {C P Ty : Type} [Code C P] [PointReading P] [DecidableEq Ty]
  {R : SeqRun C P Ty} {m n : Machine P} {s : StrandId} {st dest : Strand P} {g : Frame P}
  {prior : Holder Ty → Loc Ty → Prop} {rs : List (Nat × Nat)} {v : Valuation}

omit [PointReading P] in
private theorem stack_of_replace {x : Strand P} {u : Machine P} {e : List Effect}
    (look : m.strand? s = some st) (found : n.strand? s = some dest)
    (id : x.id = s) (stack : x.frames = st.frames) (strands : u.strands = m.strands)
    (eq : n = commit (u.setStrand x) e) : dest.frames = st.frames := by
  rw [eq] at found
  obtain ⟨y, hy, frames⟩ := same_stacks look id stack strands found
  exact frames.trans (congrArg Strand.frames (Option.some.inj (hy.symm.trans look)))

/-- A cleanup without a delivery keeps the assignment. The selected
frame can install its next row's operands separately with Landing.resume. -/
theorem Landing.pending (account : Account R.toRealized m g.act prior rs v)
    (free : R.toRealized.MemberFree) (before : Reaches R.code R.env (Machine.start R.code) m)
    (reach : R.Reached m) (start : R.Arrival m) (live : m.ended = none)
    (step : stepBy R.code R.env m s = some n)
    (look : m.strand? s = some st) (found : n.strand? s = some dest)
    (due : st.pending ≠ []) (noDelivery : ∀ o p tail, st.pending ≠ .endOfLife o (some p) :: tail)
    (mem : g ∈ dest.frames) :
    Landing R.toRealized m n (.strand s) g.act v prior rs v prior := by
  have after := before.tail (s := .strand s) step
  have sid := ExitOthers.strand_id look
  have preserve (stack : dest.frames = st.frames) {Z : Root → Prop}
      (same : StrandLocal.SameOn Z m.store n.store)
      (bindings : ∀ h ∈ st.frames, StrandLocal.BindRead Z m.store n.store h.act)
      (refs : RefsKept m.store n.store g.act)
      (away : ∀ r, Named R m.store g r → Z r) :
      Landing R.toRealized m n (.strand s) g.act v prior rs v prior := by
    have was : g ∈ st.frames := stack ▸ mem
    obtain ⟨fn, j, b, a, _, point, body, state, _⟩ := start.agreed.share live s st look g was
    obtain ⟨G, paths⟩ := account.at_frame (R := R) free before look was point body state
    have types : R.rootTy dest.frames n.store = R.rootTy st.frames m.store := by
      rw [stack]
      exact StrandLocal.stackRootTy_congr same _ bindings
    have kept : Paths prior R.tc v n.store (R.rootTy dest.frames n.store) g.act G b a := by
      refine paths.kept (ranges_at live start.agreed.agree look was) refs ?_
        (fun _ _ _ r _ _ => congrFun types r)
      rintro h hx valid r ⟨value, ts, root, targets, sel⟩
      exact same.root r (away r ⟨h.name, value, ts, root, targets, sel, fn, j, b, a,
        point, body, state, h, hx, valid, rfl⟩)
    have both := Paths.account (R := R) (m := m) (old := v) kept free after found mem point body state
      account.operands (.inl rfl)
    exact ⟨both.1, both.2, fun _ _ => rfl, .kept⟩
  cases hp : st.pending with
  | nil => exact (due hp).elim
  | cons head tail =>
    have origin := pendingHeadOrigin C P Ty R m s st head tail reach live look hp
    cases head with
    | endOfLife o recv =>
      cases recv with
      | some p => exact (noDelivery o p tail hp).elim
      | none =>
        obtain ⟨u, pend, ends, eq⟩ := ConsumeKeeps.endOfLife_step_shape step look hp
        have ext := (ConsumeKeeps.endOfLife_shape ends).1
        have stack := stack_of_replace look found
          (x := { st with steps := st.steps + 1, pending := pend ++ tail }) sid rfl ext.strands eq
        have store : n.store = m.store := by rw [eq]; exact ext.store
        refine preserve stack (Z := fun _ => True) ?_ (fun _ _ => .of_all fun _ => trivial)
          (.of_same fun _ => by rw [store]) (fun _ _ => trivial)
        rw [store]
        exact ⟨fun _ _ => rfl, fun _ _ _ => Iff.rfl⟩
    | release p walk =>
      obtain ⟨u, pend, e, release, eq⟩ := ConsumeKeeps.release_step_shape step look hp
      obtain ⟨store, put, ext, _⟩ := ConsumeKeeps.release_shape release
      have stack := stack_of_replace look found
        (x := { st with steps := st.steps + 1, pending := pend ++ tail }) sid rfl ext.strands eq
      have was : g ∈ st.frames := stack ▸ mem
      have released : ConsumeKeeps.Released p.root m.store n.store := by
        rw [show n.store = store from by rw [eq]; exact ext.store]
        exact ConsumeKeeps.Released.of_put put
      suffices pair : ConsumeKeeps.NoRef p.root m.store ∧ ConsumeKeeps.RootUnheld R m s p.root from
        preserve stack released.sameOn (fun h _ => released.bindRead pair.1 h.act)
          (released_refs released pair.1 g.act) (fun _ named => named_ne pair.2 look was named)
      rcases origin with ⟨k, o, place⟩ | ⟨f, callers, frames, binding⟩ | ⟨a, gone, _⟩ | replaced
      · subst place
        exact ConsumeKeeps.object_unheld exitStackOrigins stateRootsHeld awaitedStatesHeld reach live look hp
      · refine ⟨?_, ConsumeKeeps.rootUnheld_binding exitStackOrigins reach live look due frames binding⟩
        by_cases whole : p.path = []
        · exact wholeBindingReleaseHoldsNoRef C P Ty R m s st f callers p walk tail reach live look hp
            frames binding whole
        obtain ⟨_, owned⟩ := OwedBinding.root_owned_of_put put whole
        intro w hw
        rw [owned] at hw
        cases hw
        rfl
      · rw [gone] at was
        cases was
      · refine ⟨replacedReleaseHoldsNoRef C P Ty R m s st p walk tail reach live look hp replaced, ?_⟩
        obtain ⟨a, x, rep, own, root, _, _, _, last⟩ := replaced
        have owed : Pending.drop a ∈ st.pending := by
          rw [hp]
          exact List.mem_cons_of_mem _ (List.mem_of_getLast? last)
        exact ConsumeKeeps.rootUnheld_replaced exitStackOrigins reach live look due rep own owed root
    | drop a =>
      obtain ⟨left, own, _⟩ := origin
      obtain ⟨x, e, id, frames, _, eq⟩ := OwedRetire.drop_step_shape step look hp
      have strands : ((m.emit s (activationEnd m a)).dropActivation a).strands = m.strands :=
        (Machine.dropActivation_strands _ _).trans (Machine.emit_strands m s _)
      have stack := stack_of_replace look found id frames strands eq
      have was : g ∈ st.frames := stack ▸ mem
      rcases left with gone | rep
      · rw [gone] at was
        cases was
      have store : n.store = m.store.dropActivation a := by
        rw [eq]
        show ((m.emit s (activationEnd m a)).dropActivation a).store = _
        rw [Machine.dropActivation_store, Machine.emit_store]
      have roots : ∀ r, (∀ y, r ≠ .binding a y) → n.store.root? r = m.store.root? r := by
        rw [store]
        exact fun _ ne => RootKept.dropActivation_same m.store a ne
      have kept : ∀ h ∈ st.frames, ∀ i y, Root.binding h.act i ≠ .binding a y :=
        fun h hh _ _ eq => rep.ne h hh (Root.binding.inj eq).1
      refine preserve stack (Z := fun r => ∀ y, r ≠ .binding a y) ⟨roots, ?_⟩
        (fun h hh => .of_all (kept h hh)) (.of_same fun i => roots _ (kept g was i)) ?_
      · intro b i hb
        have ne : b ≠ a := by rintro rfl; exact hb i rfl
        rw [store]
        show b ∈ m.store.acts.filter (· != a) ↔ _
        simp [ne]
      · intro r named y
        have owed : Pending.drop a ∈ st.pending := by rw [hp]; exact List.mem_cons_self
        exact named_ne (ConsumeKeeps.rootUnheld_replaced (p := ⟨.binding a y, []⟩)
          exitStackOrigins reach live look due rep own owed rfl) look was named

end Kernel.CaptureArrival
