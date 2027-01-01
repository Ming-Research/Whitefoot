module

public import Whitefoot.DescribeProof.Returns.ReferentCuts
public import Whitefoot.DescribeProof.Returns.TerminalKept

/-!
# Writing a result back to a parameter's storage

Before a call the caller selects the place its result goes to. Under a parameter's root that
place lies under a path the calling node writes, which stands at the arguments (`WritePath`).
So it is one the caller's row writes (`WritePath.row_write`), the replay of the call's writes
leaves it apart from what other roots read, and the row is still attributed the write in the
store the call leaves, where the way to the place is kept (`formal_at_return`).
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open StateProof StateProof.CallWrites StateProof.UnderRow CallWriteApart RootsMade FormalsApart OwnWriteApart
open _root_.Kernel.WaysKept

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {s : StrandId}
  {g : Frame SourcePt} {i j : Nat} {body : Body R.BodyTy} {fn : Fn R.BodyTy R.Clause} {view : BodyView R.BodyTy}
  {n : Nat} {o : OverlapAt R.BodyTy} {rt : Root → Option R.BodyTy}

/-- The values around a place are there, each of a kind that has parts. -/
def AroundHeld (s : Store) (p : Place) : Prop := ∀ z : Place, z.covers p = true → z ≠ p → SameParent s s z

theorem AroundHeld.above {s : Store} {p : Place} (around : AroundHeld s p) (c : Place) (l : Path) (ne : l ≠ [])
    (over : (c.below l).covers p = true) : (ownedAt s c).isSome = true := by
  have strict : c ≠ p := by
    intro e
    subst e
    have len := (ov_covers_iff.1 over).2.length_le
    have pos := List.length_pos_iff.2 ne
    simp only [Place.below, List.length_append] at len
    omega
  rcases around c (ov_covers_trans (ov_covers_below c l) over) strict with
    ⟨_, _, _, _, here, _⟩ | ⟨_, _, here, _⟩ <;> rw [here] <;> rfl

variable {S : State (R.setting src)} {a : ArrivalAt (R.setting src)} {held : SValuation → Prop} {v : SValuation}
  {root ver : String} {d : FormalReads} {p : Place}

/-- The row counted for the entry such a path begins with, and its places. -/
theorem _root_.Kernel.WritePath.row {placeTy : (R.setting src).Ty → Option R.BodyTy}
    (within : StepsWithin (R.setting src) (R.cells src) placeTy)
    (K : RowFacts R w permits src env start received made earlier s g i j body fn view n o rt)
    (on : OnEdge R src made earlier s g [] S a held) (cover : CoversUnder (R.setting src) S a v)
    (rooted : S.formalsRooted = true) (mem : (root, ver) ∈ S.roots) (formal : S.formal? root = some d)
    (path : WritePath R w src made g view n o a.store d.parameter p) (around : AroundHeld a.store p) :
    ∃ ty c, S.tyOf ver = some ty ∧ a.capture d = some c ∧ heldRange c = d.mode.isSome ∧
      ∃ row ∈ d.writes, row.measured = false ∧
        (d.mode.isSome = true → FromElements (row.region (frozenIndex S a.entry (a.inputs d) d))) ∧
        (∃ t, (d.parameter, t, BindMode.ref) ∈ body.params ∧ Stepped (R.setting src)
          (Grouped (Rooted (R.cells src) placeTy d.mode.isSome ty t) (R.cells src) placeTy
            fun x => frozenIndex S a.entry (a.inputs d) d (.name x))
          d.mode.isSome ty (row.region (frozenIndex S a.entry (a.inputs d) d))) ∧
        ∃ ps, row.places (R.setting src) (fun x => frozenIndex S a.entry (a.inputs d) d (.name x)) ty c
          (captureContents a.store c) = some ps ∧ ∃ q ∈ ps, q.covers p = true := by
  letI := R.bodyTypes src
  obtain ⟨y, hy, writes, param, steps, l, x, X, res, sel, plain, stands, variants, fits, z, hz, under⟩ := path
  obtain ⟨ty, t, _, c, x', hty, F, _, _, inParams⟩ := formal_at K on cover rooted mem formal (t := a.store) fun _ _ => rfl
  have same : x' = x := Option.some.inj (F.root.symm.trans sel)
  subst same
  obtain ⟨e, k, us, entry, res', sh, vals⟩ := OwnEntry.written_entry K.node.eff2 K.node.bound hy writes param
    steps res (w.callVal made g) (K.node.projection y hy _ param)
  have direct := (ViewsProof.stepwise_at steps res).2.1
  obtain ⟨row, listed, unmeasured, goes, whole, ps, places, covered⟩ :=
    OwnEntry.written_row (k := k) F.listed F.read entry res' sh vals F.mode F.typed F.sel stands variants fits
      (CallProof.deref_of.1 direct) plain hz under around.above
  exact ⟨ty, c, hty, F.held, F.mode, row, listed, unmeasured, from_elements goes whole,
    ⟨t, inParams, stepped_of_goes within goes whole⟩, ps, places, covered⟩

/-- The comparisons at the arguments take such a place as they take one the call writes. -/
theorem _root_.Kernel.WritePath.row_write {placeTy : (R.setting src).Ty → Option R.BodyTy}
    (within : StepsWithin (R.setting src) (R.cells src) placeTy)
    (K : RowFacts R w permits src env start received made earlier s g i j body fn view n o rt)
    (outside : EntryRecords.OutsideRefs (R.reading src made earlier s g).entry g.readAct)
    (on : OnEdge R src made earlier s g [] S a held) (hv : held v) (cover : CoversUnder (R.setting src) S a v)
    (rooted : S.formalsRooted = true) (version : S.rootVer root = some ver) (formal : S.formal? root = some d)
    {base : Place} (here : a.place root = some base) (below : p.root = base.root)
    (typed : (RowEdit.addressTy (R.cells src) a.store rt p).isSome = true)
    (path : WritePath R w src made g view n o a.store d.parameter p) (around : AroundHeld a.store p) :
    RowWrite R w src made g fn.boundary o rt S a (root, p) := by
  letI := R.bodyTypes src
  have mem := mem_of_lookup _ version
  obtain ⟨_, _, _, t, D, O, T⟩ := trail_on K outside on ⟨v, hv⟩
  refine ⟨⟨ver, base, mem, version, here, below⟩, fun d' formal' => ?_⟩
  obtain rfl : d = d' := Option.some.inj (formal.symm.trans formal')
  obtain ⟨ty, c, hty, cap, _, row, listed, unmeasured, _, _, ps, places, covered⟩ :=
    path.row within K on cover rooted mem formal around
  have attributed : attributedWrite S a root p true = true :=
    RowPlaces.attributed_of formal cap (by rw [version]; exact hty) listed unmeasured places covered
  obtain ⟨_, _, _, _, _, hty', F, content, _⟩ := formal_at K on cover rooted mem formal (T.at_ mem formal)
  refine ⟨.inl typed, placed_of_attributed (step := true) K.node.lawful K.node.cells T.wrote F K.node.whole K.node.below
    T.since formal version hty' ?_⟩
  rw [attributed_at (a := a) (b := { a with store := t }) formal F.held F.held rfl rfl content]
  exact attributed

/-- The write of a result to a parameter's storage is attributed to the caller's row and
apart from what its other roots read, at a cut of the continuation that leaves the store the
call left. What is asked of that store is the way to the place (`kept`). -/
theorem formal_at_return (c : ArgumentsMade R src) (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received c.made c.earlier)
    (K : RowFacts R w permits src env start received c.made c.earlier c.s c.g i j body fn view n o rt)
    (outside : EntryRecords.OutsideRefs (R.reading src c.made c.earlier c.s c.g).entry c.g.readAct)
    (on : OnEdge R src c.made c.earlier c.s c.g [] c.state c.a1 c.args)
    {a2 b : ArrivalAt (R.setting src)} {finish : Store} {result : Held}
    (replay : ∀ v, c.args v → CoversUnder (R.setting src) c.state c.a1 v →
      ReplayedWrites (callPlaces (R.setting src) c.state c.info v c.a1.store) c.a1 a2 finish)
    {first rest : List (Act (R.setting src))} (cut : c.after = first ++ rest) {out : SValuation → Prop}
    (taken : ActsTaken (R.setting src) (callContinuation (R.setting src) c.state c.info) first a2 b
      (FromCall c.state c.info c.a1 a2 result c.args) out) (store : b.store = a2.store)
    {u : SValuation} (hu : out u)
    (cov : CoversUnder (R.setting src) ((callContinuation (R.setting src) c.state c.info).applyAll first) b u)
    (rooted : ((callContinuation (R.setting src) c.state c.info).applyAll first).formalsRooted = true)
    (version : ((callContinuation (R.setting src) c.state c.info).applyAll first).rootVer root = some ver)
    (formal : ((callContinuation (R.setting src) c.state c.info).applyAll first).formal? root = some d)
    {base : Place} (here : b.place root = some base) (below : p.root = base.root)
    (typed : (RowEdit.addressTy (R.cells src) c.a1.store rt p).isSome = true)
    (path : WritePath R w src c.made c.g view n o c.a1.store d.parameter p) (around : AroundHeld c.a1.store p)
    {placeTy : (R.setting src).Ty → Option R.BodyTy} (within : StepsWithin (R.setting src) (R.cells src) placeTy)
    (kept : ∀ old ty h' t, (d.parameter, t, BindMode.ref) ∈ body.params →
      c.state.rootVer root = some old → c.state.tyOf old = some ty → c.a1.capture d = some h' →
      ∀ row ∈ d.writes, row.measured = false → ∀ r, placeOf h' r = some p →
        r = [] ∨ ∃ x y, captureContents c.a1.store h' = some x ∧ captureContents a2.store h' = some y ∧
          WayKept (R.setting src) (Grouped (Rooted (R.cells src) placeTy d.mode.isSome ty t) (R.cells src) placeTy
              fun x => frozenIndex c.state c.a1.entry (c.a1.inputs d) d (.name x))
            (fun x => frozenIndex c.state c.a1.entry (c.a1.inputs d) d (.name x))
            (row.region (frozenIndex c.state c.a1.entry (c.a1.inputs d) d)) ty h' x y r) :
    attributedWrite ((callContinuation (R.setting src) c.state c.info).applyAll first) b root p true = true ∧
      PlaceApart ((callContinuation (R.setting src) c.state c.info).applyAll first) b root p := by
  have laws := h.laws
  obtain ⟨w0, hw0, cov0, _⟩ := continuation_operand h.accepts h.reads laws c.at_ cut taken hu
  have R0 := replay w0 hw0 cov0
  have same : c.a1.sameBut a2 := R0.same
  have mem := mem_of_lookup _ version
  obtain ⟨old, h', ty, kf⟩ := formal_at_cut h.accepts h.reads laws c.at_ same cut taken hu cov rooted mem formal
  have rooted0 := formed_roots (call_formed h.accepts h.reads c.at_.into c.at_.state).1
  have wf := Formed.accepted_wellFormed R src h.accepts h.reads laws _ _ c.at_.state
  have once : OneEach c.state := acts_once laws (Extend.wellFormed_iff.1 wf)
    (transfers_formed R src h.accepts h.reads _ _ _ (call_formed h.accepts h.reads c.at_.into c.at_.state).2)
    (states_once h.accepts h.reads laws _ _ c.at_.state)
  have version0 : c.state.rootVer root = some old := once.listed_ver kf.mem
  have acts := (continuation_acts h.accepts h.reads c.at_)
  have shut : Opening.Closed first := fun act mem => acts.1 act (by rw [cut]; exact List.mem_append_left _ mem)
  have places := closed_places taken shut (same.2.1.trans c.at_.place) ⟨u, hu, cov⟩
  have here0 : c.a1.place root = some base := by rw [c.at_.place, ← places]; exact here
  have good := path.row_write within K outside on hw0 cov0 rooted0 version0 kf.formal here0 below typed around
  have apart := c.written_back h free so K outside on hw0 cov0 good
    (fun none_ => nomatch kf.formal.symm.trans none_) around R0
  have names : ∃ x, referentBinding root = some x := by
    cases kind : referentBinding root with
    | some x => exact ⟨x, rfl⟩
    | none =>
      have formed := acts.2
      rw [cut, FormsProof.actsFormed_append, Bool.and_eq_true] at formed
      cases (ordinary_at_cut h.accepts h.reads laws c.at_ kind formed.1).symm.trans formal
  obtain ⟨name, ref⟩ := names
  refine ⟨?_, reads_apart_at_cut h.accepts h.reads laws K.reach outside c.at_ same cut taken hu cov rooted store ref
    here below apart⟩
  obtain ⟨ty', c', hty, cap, mode, row, listed, unmeasured, front, ⟨t, inParams, steps⟩, ps, written, covered⟩ :=
    path.row within K on cov0 rooted0 kf.mem kf.formal around
  obtain rfl : c' = h' := Option.some.inj (cap.symm.trans kf.before)
  obtain rfl : ty' = ty := Option.some.inj (hty.symm.trans kf.typeBefore)
  exact attributed_kept (S := c.state) (a := c.a1) formal kf.after version kf.typeAfter kf.frozen mode kf.typed
    listed unmeasured front steps (by
      rw [store]
      exact kept old ty' c' t inParams version0 hty cap row listed unmeasured) written covered

/-- A result that goes to the state an atomic statement opened is apart from what the
caller's other roots read, where one name alone stands for that state. The function's row
says nothing of such a write [EFF-2]. -/
theorem opened_at_return (c : ArgumentsMade R src) (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received c.made c.earlier)
    (K : RowFacts R w permits src env start received c.made c.earlier c.s c.g i j body fn view n o rt)
    (outside : EntryRecords.OutsideRefs (R.reading src c.made c.earlier c.s c.g).entry c.g.readAct)
    (on : OnEdge R src c.made c.earlier c.s c.g [] c.state c.a1 c.args)
    {a2 b : ArrivalAt (R.setting src)} {finish : Store} {result : Held}
    (replay : ∀ v, c.args v → CoversUnder (R.setting src) c.state c.a1 v →
      ReplayedWrites (callPlaces (R.setting src) c.state c.info v c.a1.store) c.a1 a2 finish)
    {first rest : List (Act (R.setting src))} (cut : c.after = first ++ rest) {out : SValuation → Prop}
    (taken : ActsTaken (R.setting src) (callContinuation (R.setting src) c.state c.info) first a2 b
      (FromCall c.state c.info c.a1 a2 result c.args) out) (store : b.store = a2.store)
    {u : SValuation} (hu : out u)
    (cov : CoversUnder (R.setting src) ((callContinuation (R.setting src) c.state c.info).applyAll first) b u)
    (rooted : ((callContinuation (R.setting src) c.state c.info).applyAll first).formalsRooted = true)
    {name : String} (ref : referentBinding root = some name)
    (has : HasRoot ((callContinuation (R.setting src) c.state c.info).applyAll first) root)
    (formal : ((callContinuation (R.setting src) c.state c.info).applyAll first).formal? root = none)
    {base : Place} (here : b.place root = some base) (below : p.root = base.root)
    (single : OpenedOnce c.state c.a1 p.root) (around : AroundHeld c.a1.store p) :
    attributedWrite ((callContinuation (R.setting src) c.state c.info).applyAll first) b root p true = true ∧
      PlaceApart ((callContinuation (R.setting src) c.state c.info).applyAll first) b root p := by
  have laws := h.laws
  obtain ⟨w0, hw0, cov0, _⟩ := continuation_operand h.accepts h.reads laws c.at_ cut taken hu
  have R0 := replay w0 hw0 cov0
  have same : c.a1.sameBut a2 := R0.same
  obtain ⟨⟨old, mem⟩, alike⟩ := referent_at_arguments h.accepts h.reads laws c.at_ cut ref has
  have formal0 : c.state.formal? root = none := alike.symm.trans formal
  have wf := Formed.accepted_wellFormed R src h.accepts h.reads laws _ _ c.at_.state
  have once : OneEach c.state := acts_once laws (Extend.wellFormed_iff.1 wf)
    (transfers_formed R src h.accepts h.reads _ _ _ (call_formed h.accepts h.reads c.at_.into c.at_.state).2)
    (states_once h.accepts h.reads laws _ _ c.at_.state)
  have acts := continuation_acts h.accepts h.reads c.at_
  have shut : Opening.Closed first := fun act mem => acts.1 act (by rw [cut]; exact List.mem_append_left _ mem)
  have places := closed_places taken shut (same.2.1.trans c.at_.place) ⟨u, hu, cov⟩
  have here0 : c.a1.place root = some base := by rw [c.at_.place, ← places]; exact here
  have good : RowWrite R w src c.made c.g fn.boundary o rt c.state c.a1 (root, p) :=
    ⟨⟨old, base, mem, once.listed_ver mem, here0, below⟩, fun _ some_ => nomatch formal0.symm.trans some_⟩
  have apart := c.written_back h free so K outside on hw0 cov0 good (fun _ => single) around R0
  exact ⟨by simp only [attributedWrite, formal],
    reads_apart_at_cut h.accepts h.reads laws K.reach outside c.at_ same cut taken hu cov rooted store ref here below apart⟩

end Kernel.DescribeProof.Returns
