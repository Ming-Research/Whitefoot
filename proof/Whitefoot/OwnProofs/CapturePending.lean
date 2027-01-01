module

public import Whitefoot.ConcurrencyProof.ReplaySteps
public import Whitefoot.OwnProofs.CaptureOther
public import Whitefoot.OwnProofs.StepSharesOwed

/-! # Paths across the cleanup queue -/

@[expose] public section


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

/-- A strand with something pending runs no row. -/
theorem Idle.pending {act : ActId} (look : m.strand? s = some st) (due : st.pending ≠ []) :
    Idle m n (.strand s) act := by
  intro t y f rest turn found _ _ _ clear _ _ _
  cases turn
  obtain rfl := Option.some.inj (look.symm.trans found)
  exact (due clear).elim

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
      refine paths.kept (fun _ => rfl) (ranges_at live start.agreed.agree look was) refs ?_
        (fun _ _ _ r _ _ => congrFun types r)
      rintro h hx valid r _ ⟨value, ts, root, targets, sel⟩
      exact same.root r (away r ⟨h.name, value, ts, root, targets, sel, fn, j, b, a,
        point, body, state, h, hx, valid, rfl⟩)
    have both := Paths.account (R := R) (m := m) (old := v) kept free after found mem point body state
      account.operands (.inl rfl)
    exact ⟨both.1, both.2, fun _ _ => rfl, .kept (.inl rfl) (.pending look due), .same _ _⟩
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
          (released.refs pair.1 g.act) (fun _ named => ConsumeKeeps.unread_ne (pair.2.unread s st look g was) named)
      rcases origin with ⟨k, o, place⟩ | ⟨f, callers, frames, binding⟩ | ⟨a, gone, _⟩ | replaced
      · subst place
        exact ConsumeKeeps.object_unheld exitStackOrigins stateRootsHeld awaitedStatesHeld reach live start.agreed look hp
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
        exact ConsumeKeeps.unread_ne ((ConsumeKeeps.rootUnheld_replaced (p := ⟨.binding a y, []⟩)
          exitStackOrigins reach live look due rep own owed rfl).unread s st look g was) named

/-- A close consumes the object's state and fills the owned receiver.
Use the clearance recorded at the close for the top frame and stack
order for callers. Neither change needs a new path choice. -/
theorem Landing.delivery {o : ObjId} {d : Place} {tail : List Pending}
    (account : Account R.toRealized m g.act prior rs v)
    (free : R.toRealized.MemberFree) (before : Reaches R.code R.env (Machine.start R.code) m)
    (reach : R.Reached m) (start : R.Arrival m) (live : m.ended = none)
    (step : stepBy R.code R.env m s = some n)
    (look : m.strand? s = some st) (found : n.strand? s = some dest)
    (hp : st.pending = .endOfLife o (some d) :: tail) (mem : g ∈ dest.frames) :
    Landing R.toRealized m n (.strand s) g.act v prior rs v prior := by
  have origin : ExitFacts.lifeReceiver R st.frames (some d) tail :=
    pendingHeadOrigin C P Ty R m s st _ _ reach live look hp
  rcases origin with none_ | ⟨f, callers, _, to, frames, rfl, x, tx, _, fn, j, b, rfl, point, body, decl, _⟩
  · cases none_
  cases to
  obtain ⟨u, pend, ends, eq⟩ := ConsumeKeeps.endOfLife_step_shape step look hp
  obtain ⟨ob, value, _, _, _, _, put, rfl⟩ := life_put ends
  have stack := stack_of_replace look found
    (x := { st with steps := st.steps + 1, pending := [] }) (show st.id = s from ExitOthers.strand_id look) rfl
    (endOfLife_strands ends) eq
  have was : g ∈ st.frames := stack ▸ mem
  have member : st ∈ m.strands := List.mem_of_find?_eq_some look
  obtain ⟨_, empty, clears⟩ := Receivers.delivery_held reach start.agreed st member o _
    (by rw [hp]; exact List.mem_cons_self)
  change m.store.root? (.binding f.act x) = some (.owned (.agg false 0 .nil)) at empty
  have strands : n.strands = Strands.setL m.strands { st with steps := st.steps + 1, pending := [] } := by
    rw [eq, ← endOfLife_strands ends]
    rfl
  have later : n.statementsLive :=
    HeldLive.All.step (c := R.code) (env := R.env) (src := .strand s) start.live reach.2.2.1.owes start.counted step
  have unheld : o ∉ st.holding :=
    ConsumeKeeps.life_unheld later ends (by rw [eq]; rfl) strands (fun _ => ⟨rfl, rfl⟩) member
  let mid := m.store.setRoot (ob.kind.root o) none
  have released : ConsumeKeeps.Released (ob.kind.root o) m.store mid := .of_setRoot_none _ _
  have binding (act : ActId) (z : String) : mid.root? (.binding act z) = m.store.root? (.binding act z) :=
    released.root _ (by cases ob.kind <;> intro bad <;> cases bad)
  have write : mid.put (Place.binding f.act x) (some value.received) = some n.store := by
    rw [eq]
    exact put
  have typesMid : R.rootTy st.frames mid = R.rootTy st.frames m.store :=
    rootTy_same fun h _ z => binding h.act z
  have types : R.rootTy dest.frames n.store = R.rootTy st.frames mid := by
    rw [stack]
    exact WaitingCreate.landed_types reach member frames rfl point body (by simp [Body.isOwn, decl]) write
  obtain ⟨i, l, c, a, _, site, code, state, _⟩ := start.agreed.share live s st look g was
  obtain ⟨G, paths⟩ := account.at_frame (R := R) free before look was site code state
  have wf := ranges_at live start.agreed.agree look was
  have well := released_ranges released wf
  have between : Paths prior R.tc v mid (R.rootTy st.frames mid) g.act G c a := by
    refine paths.kept (fun _ => rfl) wf (.of_same (binding g.act)) ?_ (fun _ _ _ r _ _ => congrFun typesMid r)
    rintro h hx valid r nf ⟨w, ts, root, targets, sel⟩
    have named : Named R m.store g r :=
      ⟨h.name, w, ts, root, targets, sel, i, l, c, a, site, code, state, h, hx, valid, rfl⟩
    obtain ⟨acc, held⟩ := named_at reach live look was named
    apply released.root
    intro same
    subst r
    cases k : ob.kind with
    | shared => rw [k] at held; exact unheld held
    | frozen => rw [k] at nf; cases nf
    | word => rw [k] at acc; exact acc
  have result : Paths prior R.tc v n.store (R.rootTy dest.frames n.store) g.act G c a := by
    rw [types]
    have pos := was
    rw [frames] at pos
    rcases List.mem_cons.mp pos with rfl | below
    · have law : LawfulCells R.tc := by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, law⟩ := reach.1
        exact law
      have typed : R.rootTy st.frames mid (.binding g.act x) = some tx := by
        rw [frames]
        simp [SeqRun.rootTy, stackRootTy, point, body, decl]
      have place : typedAt R.tc mid (R.rootTy st.frames mid) tx (Place.binding g.act x) = true := by
        simp [typedAt, Place.binding, typed, typeUnder, Place.covers]
      refine between.put (fun _ => rfl) law well write (fun _ eq => by cases eq) rfl place ?_ ?_
      · intro h hx valid w root
        exact (clears g callers frames i l a site state h hx valid w ((binding _ _).symm.trans root)).1
      · intro z w ts root targets same
        rw [binding, ← (Root.binding.inj same).2, empty] at root
        cases root
        cases targets
    · have order := StackOrder.activationOrder reach member
      rw [frames] at order
      have older := ((List.pairwise_cons.mp order).1 g below).2
      have same (r) (acc : ExitFacts.accessible R.order g.act r) : n.store.root? r = mid.root? r := by
        have set := write
        rw [Place.binding, Store.put_root] at set
        rw [← Option.some.inj set]
        refine Store.root?_setRoot_other _ _ ?_
        rintro rfl
        exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le older (ExitFacts.accessible.le acc))
      refine between.kept (fun _ => rfl) well (.of_same fun _ => same _ ExitFacts.accessible.self) ?_
        (fun _ _ _ _ _ _ => rfl)
      rintro h hx valid r _ ⟨w, ts, root, targets, sel⟩
      have named : Named R m.store g r :=
        ⟨h.name, w, ts, (binding _ _).symm.trans root, targets, sel, i, l, c, a,
          site, code, state, h, hx, valid, rfl⟩
      exact same r (named_at reach live look was named).1
  have both := Paths.account (R := R) (m := m) (old := v) result free (before.tail (s := .strand s) step)
    found mem site code state account.operands (.inl rfl)
  exact ⟨both.1, both.2, fun _ _ => rfl, .kept (.inl rfl) (.pending look (by rw [hp]; exact List.cons_ne_nil _ _)), .same _ _⟩

omit [PointReading P] in
/-- A pending step updates a strand record in place. In particular it
cannot add a strand, even when the last drop completes this one. -/
private theorem pending_record {c : C} {env : Env}
    (step : stepBy c env m s = some n) (look : m.strand? s = some st) (due : st.pending ≠ []) :
    ∃ x : Strand P, x.id = s ∧ x.frames = st.frames ∧ n.strands = Strands.setL m.strands x := by
  obtain ⟨u, e, taken, eq⟩ := ConsumeKeeps.stepBy_commit step
  obtain ⟨live, ⟨y, found, busy⟩, room⟩ := stepStrand_next_shape taken
  have equal := Option.some.inj (found.symm.trans look)
  subst st
  cases hp : y.pending with
  | nil => exact (due hp).elim
  | cons head tail =>
    rw [stepStrand_pending live found busy room hp] at taken
    rw [eq]
    have id := ExitOthers.strand_id found
    rcases ReplaySteps.pending_strands taken with ⟨_, _, _, strands⟩ | ⟨_, _, strands⟩
    all_goals
      refine ⟨_, ?_, ?_, strands⟩
      · exact id
      · rfl

/-- All activations on a cleanup turn, including one about to read a
row at the same program point. Only source arrival evidence is used. -/
theorem pending_landings {past future : ActId → List (Nat × Nat)} {old : ActId → Valuation}
    {origins : ActId → Holder Ty → Loc Ty → Prop}
    (accounts : ∀ act, Account R.toRealized m act (origins act) (past act) (old act))
    (free : R.toRealized.MemberFree) (before : Reaches R.code R.env (Machine.start R.code) m)
    (reach : R.Reached m) (start : R.Arrival m) (live : m.ended = none)
    (step : stepBy R.code R.env m s = some n) (goes : R.Goes m (.strand s) n)
    (look : m.strand? s = some st) (due : st.pending ≠ [])
    (shape : ∀ (fn : Nat) (b : Body Ty), R.prog[fn]? = some b → CaptureFresh.sourceShape b = true)
    (same : ∀ act i z w, (i, z) ∈ future act → (i, w) ∈ future act → z = w)
    (present : ∀ act, future act ≠ [] → ∃ t ∈ n.strands, ∃ h ∈ t.frames, h.act = act)
    (reading : ∀ t ∈ n.strands, ∀ h ∈ t.frames, future h.act ≠ [] →
      (∃ rest, t.frames = h :: rest) ∧ t.mode = .run ∧
      ∀ fn j b, R.nodeOf h.point = some (fn, j) → R.prog[fn]? = some b →
        ∀ i z, (i, z) ∈ future h.act → CaptureFresh.freshAt b j i = true)
    : ∀ act, ∃ next origin, Landing R.toRealized m n (.strand s) act (old act)
      (origins act) (future act) next origin := by
  obtain ⟨x, id, frames, strands⟩ := pending_record step look due
  have after := before.tail (s := .strand s) step
  refine turn_landings (src := .strand s) accounts free before reach start live step goes
    shape same present reading ?_ ?_
  · intro t found h mem
    change n.strand? s = some t at found
    have equal : t = x := (strand_after strands id found).elim And.right (fun h => (h.1 rfl).elim)
    subst t
    have kept : Landing R.toRealized m n (.strand s) h.act (old h.act) (origins h.act)
        (past h.act) (old h.act) (origins h.act) := by
      by_cases delivery : ∃ o p tail, st.pending = .endOfLife o (some p) :: tail
      · obtain ⟨o, p, tail, hp⟩ := delivery
        exact Landing.delivery (R := R) (accounts _) free before reach start live step look found hp mem
      exact Landing.pending (R := R) (accounts _) free before reach start live step look found due
        (fun o p tail hp => delivery ⟨o, p, tail, hp⟩) mem
    by_cases empty : future h.act = []
    · rw [empty]
      exact ⟨_, _, ⟨by simp, kept.account.paths⟩, kept.update, kept.waiting, kept.history, .same _ _⟩
    obtain ⟨⟨rest, stack⟩, run, fresh⟩ := reading _ (List.mem_of_find?_eq_some found) h mem empty
    have was : h ∈ st.frames := frames ▸ mem
    obtain ⟨fn, j, b, a, _, point, body, state, _⟩ := start.agreed.share live s st look h was
    rw [← id] at found
    obtain ⟨next, land⟩ := Landing.resume (R := R) kept (.pending look due) free after found stack run point body state
      (shape fn b body) (fresh fn j b point body) (same h.act)
    exact ⟨next, _, land⟩
  · intro t ht missing
    have now := strand?_of_nodup (strandIds_nodup after) ht
    rcases strand_after strands id now with ⟨eq, _⟩ | ⟨_, prior⟩
    · rw [eq, look] at missing
      contradiction
    · rw [prior] at missing
      contradiction

end Kernel.CaptureArrival
