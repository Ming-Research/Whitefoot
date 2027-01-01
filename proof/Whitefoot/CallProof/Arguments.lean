module

public import Whitefoot.CallProof.Covers
public import Whitefoot.CallProof.Points
public import Whitefoot.CallProof.RangeElements
public import Whitefoot.ComparedCalls

/-!
# A call's arguments do not interfere [EFF-5]

`argumentsDoNotInterfere` applies the judgment of a call to the store of the
machine that makes it, where the answers of the state and of the function's
row are true. `comparedPathsApartAt` applies it to what the compared paths select
during the whole call (`ComparedPathsApart`), with what the row says of that
(`RowRangesApartHoldsAt`), and `argumentsApart` adds the integers the call passes by
value (`ValueArgsRealized`).
-/

@[expose] public section


namespace Kernel
namespace CallProof

open RowComparison

theorem compared_mem {es fs ks : List CallEffect} {a b : CallEffect} (h : (a, b) ∈ comparedPairs es fs ks) :
    a ∈ es ++ fs ++ ks ∧ b ∈ es ++ fs ++ ks := by
  have first {x : CallEffect} (h : x ∈ es) : x ∈ es ++ fs ++ ks :=
    List.mem_append_left _ (List.mem_append_left _ h)
  unfold comparedPairs at h
  dsimp only at h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨i, _, h⟩ := List.mem_flatMap.mp h
      obtain ⟨j, _, h⟩ := List.mem_filterMap.mp h
      have both : a ∈ es ∧ b ∈ es := by
        split at h
        · rename_i x y hx hy
          have eq : (x, y) = (a, b) := by
            split at h
            · split at h
              · exact Option.some.inj h
              · split at h
                · split at h
                  · cases h
                  · exact Option.some.inj h
                · cases h
            · cases h
          cases eq
          exact ⟨List.mem_of_getElem? hx, List.mem_of_getElem? hy⟩
        · cases h
      exact ⟨first both.1, first both.2⟩
    · obtain ⟨f, hf, h⟩ := List.mem_flatMap.mp h
      obtain ⟨e, he, eq⟩ := List.mem_map.mp h
      cases eq
      exact ⟨List.mem_append_left _ (List.mem_append_right _ hf), first (List.mem_filter.mp he).1⟩
  · obtain ⟨f, hf, h⟩ := List.mem_flatMap.mp h
    obtain ⟨e, he, eq⟩ := List.mem_map.mp h
    cases eq
    exact ⟨List.mem_append_right _ hf, first he⟩

/-- The locations of a pair an accepted call compares, which the state's
answers and the row's separate in one order or the other. -/
theorem compared_locations {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K] {self callee : Boundary T K}
    {o : OverlapAt T} {site : CallSite} {x y : CallEffect} (none_ : (eff5Check (o.withRow self) callee site).isNone = true)
    (pair : (x, y) ∈ comparedPairs (callAccesses callee site.args) (footprint callee site.args) (keySetReads site) ∨
      (y, x) ∈ comparedPairs (callAccesses callee site.args) (footprint callee site.args) (keySetReads site))
    (writes : (x.access.write || y.access.write) = true) :
    ∃ lx ly, o.resolve x.access.path = some lx ∧ o.resolve y.access.path = some ly ∧
      (judgeLoc o.tc (o.withRow self).pr lx ly = .disjoint ∨ judgeLoc o.tc (o.withRow self).pr ly lx = .disjoint) := by
  rcases pair with h | h
  · obtain ⟨l, l', hl, hl', j⟩ := disjoint_locations (ViewsProof.compared_apart none_ h writes)
    exact ⟨l, l', hl, hl', .inl j⟩
  · obtain ⟨l', l, hl', hl, j⟩ :=
      disjoint_locations (ViewsProof.compared_apart none_ h (by rw [Bool.or_comm]; exact writes))
    exact ⟨l, l', hl, hl', .inr j⟩

theorem argumentsDoNotInterfere : ArgumentsDoNotInterfere := by
  intro T K C P _ _ _ _ _ prog c r env m s st fr fn i f b site callee x y accepted paths cells written answers held
    targets rows run at_ hf hb call resolved pair writes sy Y hY
  have passes := (accepted_body accepted hf hb).2 i
  rw [fn_name hf] at passes
  obtain ⟨callee', resolved', judged⟩ := accepted_call passes call
  obtain rfl := Option.some.inj (resolved'.symm.trans resolved)
  obtain ⟨facts, clears⟩ := rowFacts (entry := m.store) (ans := ((r.states fn i).withRow f.boundary).pr) (cells fn i)
    (held s st fr run) (fun q no yes => answers s st fr fn i q run at_ (own_answer no yes))
    (fun _ _ yes => ⟨yes, fun _ _ _ _ => ⟨trivial, trivial⟩⟩) (rows s st fr fn i f run at_ hf)
  have noSummary : callee'.NamesNoSummary := by
    unfold boundaryOf at resolved
    obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp resolved
    exact written g (List.mem_of_find?_eq_some hg)
  have isNone : (eff5Check ((r.states fn i).withRow f.boundary) callee' site).isNone = true := by
    rw [judged]
    rfl
  obtain ⟨lx, ly, hx, hy, j⟩ := compared_locations isNone pair writes
  have mem : x ∈ callAccesses callee' site.args ++ footprint callee' site.args ++ keySetReads site := by
    rcases pair with h | h
    · exact (compared_mem h).1
    · exact (compared_mem h).2
  have stands : ∀ {a : CodePath} {l : Loc T}, (r.states fn i).resolve a = some l → r.standsAt m fr fn i a = true →
      l.heldAt (r.states fn i).tc (r.val m fr) m.store fr.readAct (r.targets m fr) = true ∧
        l.targetHeld (r.states fn i).tc (r.val m fr) m.store fr.readAct (r.targets m fr) = true := by
    intro a l res h
    unfold Realization.standsAt at h
    rw [res] at h
    exact Bool.and_eq_true_iff.mp h
  have selects : ∀ {a : CodePath} {l : Loc T} {X : Sel}, (r.states fn i).resolve a = some l →
      r.selectedAt m fr fn i a = some X →
      l.select (r.states fn i).tc (r.val m fr) m.store fr.readAct (r.targets m fr) = some X := by
    intro a l X res h
    unfold Realization.selectedAt OverlapAt.selected at h
    rw [res] at h
    exact h
  obtain ⟨hly, tly⟩ := stands hy sy
  have sY := selects hy hY
  refine ⟨fun X sx hX => ?_, fun n Z sz hZ => ?_⟩
  · obtain ⟨hlx, tlx⟩ := stands hx sx
    have sX := selects hx hX
    rcases j with j | j
    · exact ViewsProof.locationsApart facts j hlx hly tlx tly sX sY
    · exact (ViewsProof.locationsApart facts j hly hlx tly tlx sY sX).swap
  · cases res : (r.states fn i).resolve (x.access.path.upTo n) with
    | none =>
      unfold Realization.standsAt at sz
      rw [res] at sz
      cases sz
    | some lz =>
      obtain ⟨hlz, tlz⟩ := stands res sz
      obtain ⟨_, res', cut⟩ := paths.cut fn i x.access.path n lx hx
      obtain rfl := Option.some.inj (res.symm.trans res')
      exact ViewsProof.cutClears facts clears j cut
        (paths.resolved _ _ _ _ hx)
        (ViewsProof.comparedTargetsHeld targets paths run at_ hf hb call noSummary mem hx) hlz tlz hly tly
        (selects res hZ) sY

/-- The paths compared at a call are separated in the calling store, each read as
the call reaches it too. This part of EFF-5 needs no activation or parameter
bindings. -/
theorem comparedPathsApartAt {T K C P : Type} [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] [PointReading P] {prog : Prog T K}
    {c : C} {r : Realization T P} {env : Env} {m : Machine P} (laid : Laid prog c r)
    (paths : PathsResolveByStep prog r)
    (cells : ∀ fn i, LawfulCells (r.states fn i).tc)
    (answers : AnswersHoldAt c env r m) (held : ReferencesHeldAt c env m)
    (ranges : RowRangesApartHoldsAt c env prog r m) {s : StrandId}
    {st : Strand P} {fr : Frame P} {fn : String} {i : Nat}
    {f : Fn T K} {b : BodyView T} {site : CallSite} {callee : Boundary T K}
    (run : RunningFrame c env m s st fr)
    (at_ : r.site fr.point = some (fn, i)) (hf : prog.fn? fn = some f) (hb : f.body = some b)
    (call : (b.node i).callSite? = some site) (resolved : boundaryOf prog site.callee = some callee) :
    ComparedPathsApart r m fr fn i site callee := by
  have passes := (accepted_body laid.accepted hf hb).2 i
  rw [fn_name hf] at passes
  obtain ⟨callee', resolved', judged⟩ := accepted_call passes call
  obtain rfl := Option.some.inj (resolved'.symm.trans resolved)
  refine ⟨fun x y pair writes lx ly hx hy lx' ly' rx ry => ?_, fun ps a l mem inside res =>
    paths.passed fn f b i site ps a l hf hb (laid.reached run at_ hf hb) call mem inside res⟩
  obtain ⟨l₁, l₂, h₁, h₂, j⟩ := compared_locations (o := r.states fn i) (self := f.boundary)
    (by rw [judged]; rfl) pair writes
  obtain rfl := Option.some.inj (h₁.symm.trans hx)
  obtain rfl := Option.some.inj (h₂.symm.trans hy)
  have during := (ranges s st fr fn i f run at_ hf).during
  have walks : RowWalks (r.states fn i).tc (widened ((r.states fn i).withRow f.boundary).pr) (r.val m fr) m.store
      fr.readAct := by
    intro P Q says
    rcases says with says | says
    · obtain ⟨p, q, says, rp, rq, hp, hq⟩ := widened_apart.mp says
      have h := during p q P.steps Q.steps (.inl says) hp hq
      rw [← rp, ← rq] at h
      exact h
    · obtain ⟨q, p, says, rq, rp, hq, hp⟩ := widened_apart.mp says
      have h := during p q P.steps Q.steps (.inr says) hp hq
      rw [← rp, ← rq] at h
      exact h
  have answers : ∀ q, q.isApart = false → widened ((r.states fn i).withRow f.boundary).pr q = true →
      q.holds (r.states fn i).tc (r.val m fr) m.store fr.readAct = true := by
    intro q no says
    have says : ((r.states fn i).withRow f.boundary).pr q = true := by
      cases q <;> first
        | exact says
        | cases no
    exact answers s st fr fn i q run at_ (own_answer no says)
  exact locations_walk (cells fn i) (held s st fr run) answers walks
    (j.imp (judgeLoc_widen rx ry) (judgeLoc_widen ry rx))

/-- EFF-5's judgment of an accepted call in the store of the machine that
makes it, and the integers it passes by value. -/
theorem argumentsApartAt {T K C P : Type} [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] [PointReading P] {prog : Prog T K}
    {c : C} {r : Realization T P} {env : Env} {m : Machine P} (laid : Laid prog c r)
    (values : ValueArgsRealizedAt c env prog r m) (paths : PathsResolveByStep prog r)
    (cells : ∀ fn i, LawfulCells (r.states fn i).tc)
    (answers : AnswersHoldAt c env r m) (held : ReferencesHeldAt c env m)
    (ranges : RowRangesApartHoldsAt c env prog r m) {s : StrandId}
    {st : Strand P} {fr : Frame P} {fn : String} {i : Nat}
    {f : Fn T K} {b : BodyView T} {site : CallSite} {callee : Boundary T K} {store : Store} {evs : List RowEvent}
    {ctl : Control P} {args : List (String × Held)} (run : RunningFrame c env m s st fr)
    (at_ : r.site fr.point = some (fn, i)) (hf : prog.fn? fn = some f) (hb : f.body = some b)
    (call : (b.node i).callSite? = some site) (resolved : boundaryOf prog site.callee = some callee)
    (ran : execRow st.reach (Code.rowAt c fr.point fr.act) m.store [] = .ok store evs ctl)
    (passed : ctl.passed = some args) : ArgumentsApart r m fr fn i site callee args := by
  refine ⟨comparedPathsApartAt laid paths cells answers held ranges run at_ hf hb call resolved, ?_⟩
  intro k move place offsets v bits signed z arg value e _ n q l t last res end_
  exact values s st fr fn i f b site store evs ctl args run at_ hf hb call ran passed k move place offsets v
    bits signed z arg value _ q l t last res end_

theorem argumentsApart {T K C P : Type} [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] [PointReading P] {prog : Prog T K}
    {c : C} {r : Realization T P} {env : Env} {m : Machine P} (laid : Laid prog c r)
    (realized : RealizesCalls c env prog r) (paths : PathsResolveByStep prog r)
    (cells : ∀ fn i, LawfulCells (r.states fn i).tc)
    (answers : AnswersHoldAt c env r m) (held : ReferencesHeldAt c env m)
    (ranges : RowRangesApartHoldsAt c env prog r m) {s : StrandId}
    {st : Strand P} {fr : Frame P} {fn : String} {i : Nat}
    {f : Fn T K} {b : BodyView T} {site : CallSite} {callee : Boundary T K} {store : Store} {evs : List RowEvent}
    {ctl : Control P} {args : List (String × Held)} (run : RunningFrame c env m s st fr)
    (at_ : r.site fr.point = some (fn, i)) (hf : prog.fn? fn = some f) (hb : f.body = some b)
    (call : (b.node i).callSite? = some site) (resolved : boundaryOf prog site.callee = some callee)
    (ran : execRow st.reach (Code.rowAt c fr.point fr.act) m.store [] = .ok store evs ctl)
    (passed : ctl.passed = some args) : ArgumentsApart r m fr fn i site callee args :=
  argumentsApartAt laid (realized.2.2 m) paths cells answers held ranges run at_ hf hb call resolved
    ran passed

end CallProof
end Kernel
