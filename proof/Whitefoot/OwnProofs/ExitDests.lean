import Whitefoot.OwnProofs.ExitRowAcc
import Whitefoot.OwnProofs.RowOwners

/-!
# The places a control writes after its row (#1584)

A control that writes the places `Control.pendingDest` names writes either the
binding an event's result goes to, which is a value written whole and so no
atomic statement's binding (`Ev.valueWrites`), or the target of an update. A
consumed target is written by the row, and the row writes no root of an atomic
statement's binding (`BinderSet.accesses_avoid`). A target that is copied has a primitive
type, and `pendingFit` says it holds no reference. So no pending destination is at
a root that holds a reference and is the binding of an atomic statement, even
at the end of the row.
-/

namespace Kernel

variable {kw : ReadWidths}
namespace Dests

open BinderSet

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}
  {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}

/-- An event whose control writes its result to binding `y` after the row. -/
def ResultEv (e : Ev Ty) (y : String) : Prop :=
  (∃ f args ws ds, e = .call f args ws ds false ∧ y ∈ ds) ∨ (∃ src t, e = .share y src t) ∨
    (∃ g, e = .handle y g) ∨ e = .joinOne y ∨ ∃ t, e = .input y t

omit [DecidableEq Ty] in
theorem ResultEv.valueWrites {e : Ev Ty} {y : String} (he : ResultEv e y) : y ∈ e.valueWrites := by
  rcases he with ⟨f, args, ws, ds, rfl, hy⟩ | ⟨src, t, rfl⟩ | ⟨g, rfl⟩ | rfl | ⟨t, rfl⟩
  · exact hy
  all_goals simp [Ev.valueWrites]

/-- The event a pending destination comes from: the binding a call's, a creation's, a
further handle's, a join's or an input's result goes to, or the one place the target of an update
selects. -/
theorem dest_shape {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty}
    {nodeOf : NodeMap P Ty} {val : Valuation} {st0 : AState Ty} {evs : List (Ev Ty)}
    {store : Store} {act : ActId} {ctl : Control P}
    (hc : controlMatches c fn prog nodeOf val st0 evs store act ctl = true) {q : Place}
    (hq : q ∈ ctl.pendingDest) :
    (∃ e y, evs.getLast? = some e ∧ ResultEv e y ∧ q = Place.binding act y) ∨
    (∃ p f args ws, evs.getLast? = some (.update p f args ws) ∧ ctl.pendingDest = [q]) := by
  cases ctl
  case input dest n =>
    simp only [Control.pendingDest, List.mem_singleton] at hq
    obtain ⟨x, t, hl, eq, _⟩ := controlMatches_input hc
    exact .inl ⟨_, x, hl, .inr (.inr (.inr (.inr ⟨t, rfl⟩))), hq.trans eq⟩
  case host name args waits dest writes n =>
    simp only [Control.pendingDest, List.mem_singleton] at hq ⊢
    obtain ⟨_, last⟩ := controlMatches_host hc
    rcases last with ⟨g, actual, ws, x, hl, _, eq⟩ | ⟨p, g, actual, ws, hl, _, _⟩
    · exact .inl ⟨_, x, hl, .inl ⟨g, actual, ws, [x], rfl, List.mem_singleton_self x⟩, hq.trans eq⟩
    · exact .inr ⟨p, g, actual, ws, hl, by rw [hq]⟩
  case endExecution name args status dest =>
    obtain ⟨g, actual, ws, d, hl, _, eq⟩ := controlMatches_end hc
    have hq : q ∈ dest.toList := hq
    rw [eq] at hq
    obtain ⟨x, hx, same⟩ := List.mem_map.mp hq
    exact .inl ⟨_, x, hl, .inl ⟨g, actual, ws, d, rfl, hx⟩, same.symm⟩
  all_goals
    unfold controlMatches at hc
    generalize nodeReleases c st0 evs = pair at hc
    obtain ⟨rels, ends⟩ := pair
  case call entry args dests resume =>
    simp only [Control.pendingDest] at hq ⊢
    have h := (Bool.and_eq_true_iff.mp hc).2
    split at h
    · rename_i g actual ws d hl
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.2] at hq
      obtain ⟨y, hy, same⟩ := List.mem_map.mp hq
      exact .inl ⟨_, y, hl, .inl ⟨g, actual, ws, d, rfl, hy⟩, same.symm⟩
    · rename_i p g actual ws hl
      simp only [Bool.and_eq_true] at h
      obtain ⟨-, hm⟩ := h
      cases dests with
      | nil => simp at hq
      | cons q' rest =>
        cases rest with
        | cons => simp at hm
        | nil =>
          obtain rfl := List.mem_singleton.mp hq
          exact .inr ⟨p, g, actual, ws, hl, rfl⟩
    · contradiction
  case create k w v dest n =>
    cases k
    case shared =>
      simp only [Control.pendingDest, List.mem_singleton] at hq
      subst hq
      have h := (Bool.and_eq_true_iff.mp hc).2
      split at h
      · rename_i x src t hl
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        exact .inl ⟨_, x, hl, .inr (.inl ⟨src, t, rfl⟩), h.1.2⟩
      · contradiction
    all_goals simp at hc
  case share o dest n =>
    simp only [Control.pendingDest, List.mem_singleton] at hq
    subst hq
    have h := (Bool.and_eq_true_iff.mp hc).2
    split at h
    · rename_i x g hl
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact .inl ⟨_, x, hl, .inr (.inr (.inl ⟨g, rfl⟩)), h.1.1⟩
    · contradiction
  case joinOne dest n =>
    simp only [Control.pendingDest, List.mem_singleton] at hq
    subst hq
    have h := (Bool.and_eq_true_iff.mp hc).2
    split at h
    · rename_i x hl
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact .inl ⟨_, x, hl, .inr (.inr (.inr (.inl rfl))), h.1⟩
    · contradiction
  all_goals simp [Control.pendingDest] at hq

/-- The one place a control writes after its row is a binding of the frame's, or
saved in the frame of the call the control makes, or takes the outcome of the
host call it makes. -/
theorem dest_called {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty} {val : Valuation}
    {st0 : AState Ty} {evs : List (Ev Ty)} {store : Store} {act : ActId} {ctl : Control P}
    (hc : controlMatches c fn prog nodeOf val st0 evs store act ctl = true) {q : Place} (hd : ctl.pendingDest = [q]) :
    (∃ y, q = Place.binding act y) ∨ (∃ entry args resume, ctl = .call entry args [q] resume) ∨
      ∃ name args waits writes next, ctl = .host name args waits q writes next := by
  rcases dest_shape hc (by rw [hd]; exact List.mem_singleton_self q) with ⟨_, y, _, _, eq⟩ | ⟨p, f, args, ws, hl, -⟩
  · exact .inl ⟨y, eq⟩
  cases ctl
  case call entry args dests resume =>
    obtain rfl : dests = [q] := hd
    exact .inr (.inl ⟨entry, args, resume, rfl⟩)
  case host name args waits dest writes next =>
    obtain rfl : dest = q := List.singleton_inj.mp hd
    exact .inr (.inr ⟨name, args, waits, writes, next, rfl⟩)
  all_goals first
    | (cases hd; done)
    | (exfalso
       unfold controlMatches at hc
       generalize nodeReleases c st0 evs = pair at hc
       obtain ⟨_, _⟩ := pair
       simp only [hl, Bool.and_false, Bool.false_eq_true] at hc
       done)
    | (exfalso
       rename_i k _ _ _ _
       unfold controlMatches at hc
       generalize nodeReleases c st0 evs = pair at hc
       obtain ⟨_, _⟩ := pair
       cases k <;> simp [hl] at hc)

omit [DecidableEq Ty] in
/-- A marked access of a step is at the one place its control writes later. -/
theorem marked_dest {tc : TypeCells Ty} {val : Valuation} {entry : Store} {act : ActId} {dests : List Place}
    {as : List Access} : ∀ {ss : List (SAccess Ty)} {before : Nat → Option Store},
      accessesMatch tc val entry before act dests as ss = true →
      ∀ a ∈ as, a.updateTarget = true → dests = [a.place] := by
  induction as with
  | nil => exact fun _ _ ha => by cases ha
  | cons x xs ih =>
    intro ss before h a ha mark
    cases ss with
    | nil => simp [accessesMatch] at h
    | cons s ss =>
      simp only [accessesMatch, Bool.and_eq_true] at h
      rcases List.mem_cons.mp ha with rfl | ha
      · obtain ⟨now, _, hm⟩ := any_witness h.1
        simp only [accessMatches, Bool.and_eq_true, mark, Bool.not_true, Bool.false_or, beq_iff_eq] at hm
        exact hm.1.2
      · exact ih h.2 a ha mark

omit [DecidableEq Ty] in
/-- A node whose last event is no transfer and whose other events end no step makes
no self transfer. -/
theorem not_transfers_of_last {node : Node Ty} {e : Ev Ty}
    (steps : ∀ e ∈ node.evs.dropLast, e.endsStep = false) (hl : node.evs.getLast? = some e)
    (he : e.isTransfer = false) : node.transfers = false := by
  rcases Guards.split_last node.evs with hnil | ⟨pre, l, hl'⟩
  · rw [hnil] at hl
    simp at hl
  · rw [hl'] at hl steps
    rw [Guards.dropLast_snoc] at steps
    have hle : l = e := by simpa using hl
    subst hle
    unfold Node.transfers
    rw [hl']
    apply List.any_eq_false.mpr
    intro d hm hx
    rcases List.mem_append.mp hm with hp | hl2
    · have h := steps d hp
      revert hx h
      cases d <;> simp [Ev.isTransfer, Ev.endsStep]
    · have hd := List.mem_singleton.mp hl2
      rw [hd] at hx
      rw [he] at hx
      cases hx

theorem nodeAccessesFrom_mem_of (c : Ctx Ty) :
    ∀ (evs : List (Ev Ty)) (k : Nat) (st : AState Ty) (e : Ev Ty), e ∈ evs →
      ∃ k' st', ∀ sa ∈ evAccesses kw c st' k' e, sa ∈ nodeAccessesFrom kw c k st evs
  | [], _, _, _, h => by cases h
  | e' :: es, k, st, e, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨k, st, fun sa hsa => by simp only [nodeAccessesFrom, List.mem_append]; exact Or.inl hsa⟩
    · obtain ⟨k', st', hk⟩ := nodeAccessesFrom_mem_of c es (k + 1) (evStep c st e').1 e h
      exact ⟨k', st', fun sa hsa => by
        simp only [nodeAccessesFrom, List.mem_append]
        exact Or.inr (hk sa hsa)⟩

/-- A consumed target of an update is a static access the step makes, marked as the
update's. -/
theorem take_access (c : Ctx Ty) (a0 : AState Ty) {evs : List (Ev Ty)} {p : RPlace Ty} {g : Nat}
    {actual : List (Arg Ty)} {ws : List (RPlace Ty)}
    (hl : evs.getLast? = some (.update p g actual ws)) (htc : targetConsumed c p = true) :
    ∃ sa ∈ nodeAccesses kw c a0 evs, sa.updateTarget = true ∧ sa.kind = .consume := by
  obtain ⟨k', st', hk⟩ := nodeAccessesFrom_mem_of c evs 0 a0 _ (Ev.mem_of_getLast? hl)
  refine ⟨⟨.consume, resolve st' p, true, some p, none⟩, hk _ ?_, rfl, rfl⟩
  simp [evAccesses, htc]

omit [DecidableEq Ty] in
theorem accessesMatch_partner {tc : TypeCells Ty} {val : Valuation} {entry : Store} {act : ActId}
    {dests : List Place} {as : List Access} :
    ∀ {ss : List (SAccess Ty)} {before : Nat → Option Store},
      accessesMatch tc val entry before act dests as ss = true →
      ∀ sa ∈ ss, ∃ a ∈ as, ∃ now, accessMatches tc val entry now act dests a sa = true := by
  induction as with
  | nil =>
    intro ss before h sa hsa
    cases ss with
    | nil => cases hsa
    | cons s ss => simp [accessesMatch] at h
  | cons x xs ih =>
    intro ss before h sa hsa
    cases ss with
    | nil => simp [accessesMatch] at h
    | cons s ss =>
      simp only [accessesMatch, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hsa with rfl | hsa
      · obtain ⟨now, _, hm⟩ := any_witness h.1
        exact ⟨x, List.mem_cons_self, now, hm⟩
      · obtain ⟨a', ha', now, hm⟩ := ih h.2 sa hsa
        exact ⟨a', List.mem_cons_of_mem _ ha', now, hm⟩

/-- No place a control writes after its row is at the root of an atomic statement's
binding that holds a reference, which the row keeps. -/
theorem dest_avoids {u : Store} {es : List RowEvent} {ctl : Control P} {fn j : Nat} {b : Body Ty}
    {node : Node Ty} {r : Root} {q0 : Place}
    {K : Machine P → Prop} (reach : R.ReachedWith K m) (run : RunningFrame R.code R.env m s st f)
    (res : R.result m st f = .ok u es ctl)
    (point : R.nodeOf f.point = some (fn, j)) (body : R.prog[fn]? = some b)
    (hn : b.nodes[j]? = some node)
    (hnone : ∀ s', R.rootTy st.frames s' r = none)
    (hbin : ∀ y, r = Root.binding f.act y → y ∈ b.atomicBinders)
    (nb : ∀ y, r = Root.binding f.act y → ∀ e ∈ node.evs, ∀ (h : RPlace Ty) (g : List (RPlace Ty)),
      e ≠ Ev.atomicBegin y h g)
    (hr : m.store.root? r = some (.ref q0)) :
    ∀ q ∈ ctl.pendingDest, q.path = [] → q.root ≠ r := by
  obtain ⟨fn', j', point', hz⟩ := realizes_at reach.1 run
  have pair := Prod.mk.inj (Option.some.inj (point.symm.trans point'))
  obtain ⟨h1, h2⟩ := pair
  rw [← h1, ← h2] at hz
  have exec := res
  unfold Realized.result at exec
  rw [exec] at hz
  obtain ⟨c, a0, node', hat, acts, leaves⟩ := stepRealizes_ok hz
  have formed := nodeFormed_of_programFormed reach.1.2.1 hat
  obtain ⟨b', body', -, hn', hc⟩ := nodeAt?_some hat
  have hb' : b = b' := Option.some.inj (body.symm.trans body')
  subst b'
  have hnd : node = node' := Option.some.inj (hn.symm.trans hn')
  subst node'
  have hcb : c.body = b := by
    subst hc
    rfl
  simp only [stepActs, Bool.and_eq_true] at acts
  intro q hq hpath hroot
  rcases dest_shape acts.2 hq with ⟨e, y, hl, hres, hqy⟩ | ⟨p, g, actual, ws, hl, hpd⟩
  · -- the binding a result goes to is a value written whole
    have hqr : r = Root.binding f.act y := hroot.symm.trans (congrArg Place.root hqy)
    have hyb := hbin y hqr
    have own := Guards.own_of_formed formed e (Ev.mem_of_getLast? hl) y hres.valueWrites
    rw [hcb] at own
    obtain ⟨t, hd⟩ := Guards.binder_ref reach.1.2.2.2.1 body hyb
    rw [Guards.not_own_of_ref hd] at own
    cases own
  · -- the target of an update
    have steps := Guards.steps_of_formed formed
    have tr : node.transfers = false :=
      not_transfers_of_last steps hl rfl
    have hacc := accesses_avoid reach run res point body hn tr hnone hbin nb
    by_cases htc : targetConsumed c p = true
    · obtain ⟨sa, hsa, hup, hk⟩ := take_access c a0 hl htc
      obtain ⟨a, ha, now, hm⟩ := accessesMatch_partner acts.1.2 sa hsa
      simp only [accessMatches, Bool.and_eq_true, beq_iff_eq] at hm
      obtain ⟨⟨⟨hkind, hupd⟩, hdest⟩, _⟩ := hm
      have hau : a.updateTarget = true := hupd.trans hup
      have hnr : a.kind ≠ .read := fun h => by
        rw [hkind, hk] at h
        cases h
      have hdest' : ctl.pendingDest = [a.place] := by
        simpa [hau] using hdest
      rw [hpd] at hdest'
      have hqa : q = a.place := List.singleton_inj.mp hdest'
      exact hacc.2 a ha hnr (by rw [← hqa]; exact hroot)
    · have htc' : targetConsumed c p = false := by simpa using htc
      have hqs : ctl.pendingDest = [q] := hpd
      have hv : u.get? q = some (.ref q0) := by
        have e1 : q = ⟨r, []⟩ := by
          cases q with
          | mk qr qp =>
            have hp2 : qp = [] := hpath
            have hr2 : qr = r := hroot
            rw [hp2, hr2]
        rw [e1]
        exact (Store.get?_root u r).trans (Eq.trans hacc.1 hr)
      have hfit := (stepLeaves_parts leaves).pendingFit
      rw [hqs] at hfit
      unfold pendingFit at hfit
      obtain ⟨t, type, _⟩ := copied_target htc'
      simp [hl, htc', type, hv] at hfit

end Dests
end Kernel
