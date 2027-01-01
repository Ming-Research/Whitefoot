module

public import Whitefoot.DescribeProof.CalleeEnds.Transport
public import Whitefoot.DescribeProof.Returns.Taken
public import Whitefoot.SafetyProof.MemberReads
public import Whitefoot.SafetyProof.PinnedEdges

/-!
# What any call gives on its return in a site's member [FN-2, REL-3, PAR-1]

`site_returned` gives what a run asks of a call's return (`RunFrom.returned`)
under every valuation the path admits. The user names one valuation that the
arguments pin, the places the row writes (`PlacesWritten`) and the values the
comparison and the clauses read (`ValuesRead`). `site_guaranteed` gives what the
callee promises, from what holds in the frame of the callee's own exit. Nothing
names a call. -/

@[expose] public section


namespace Kernel.StateProof

open Growing Extend Writes ReferentVersions StateProof.CallWrites

/-! ## The nodes a call's writes make -/

variable {σ : StateSetting}

/-- Whether a node is one of a state, is computed from older ones, or is the
version of a region a call wrote. -/
def CallMade (st : State σ) (n : SNode σ) : Prop :=
  n ∈ st.nodes ∨ NodeKind.computed n.kind = true ∨ ∃ old before src row, n.kind = .ver (.region old before src row)

theorem addNode_made {st s : State σ} (h : ∀ n ∈ s.nodes, CallMade st n) {name : String} {k : NodeKind} {ty : σ.Ty}
    (new : CallMade st ⟨name, k, ty⟩) : ∀ n ∈ (s.addNode name k ty).nodes, CallMade st n := by
  intro n mem
  cases old : s.has name with
  | true =>
    unfold State.addNode at mem
    rw [old] at mem
    exact h n mem
  | false =>
    rw [addNode_nodes s name k ty old] at mem
    rcases List.mem_cons.1 mem with rfl | mem
    · exact new
    · exact h n mem

theorem callWritten_made (st : State σ) (info : CallInfo σ) : ∀ n ∈ (callWritten σ st info).nodes, CallMade st n := by
  rw [callWritten_eq]
  refine foldl_inv (fun s => ∀ n ∈ s.nodes, CallMade st n) _ (fun s x _ h => ?_) st fun n mem => .inl mem
  unfold writeStep
  rw [writeThrough_eq]
  refine foldl_inv (fun s => ∀ n ∈ s.nodes, CallMade st n) _ (fun s x _ h => ?_) s h
  obtain ⟨t, i⟩ := x
  unfold throughStep
  dsimp only
  cases s.rootVer t.root with
  | none => exact h
  | some old =>
    dsimp only
    cases s.tyOf old with
    | none => exact h
    | some ty =>
      refine addNode_made (s := State.addNode s _ _ ty) (addNode_made h ?_) ?_
      · exact .inr (.inr ⟨_, _, _, _, rfl⟩)
      · exact .inr (.inl rfl)

/-- Two valuations that agree on a state agree on what a call's writes make of
it, with what the store holds of each written root. -/
theorem Alike.written (laws : StateLaws σ) {st : State σ} {info : CallInfo σ} {v w : SValuation} (h : Alike st v w)
    (wf : st.WellFormed = true) (formed : info.formedIn st = true) (input : String → Option Held) :
    Alike (callWritten σ st info) (v.supply (newInputs st (callWritten σ st info) input))
      (w.supply (newInputs st (callWritten σ st info) input)) := by
  have made := callWritten_inv laws (wellFormed_iff.mp wf) (callFormed_of formed)
  have below : Alike st (v.supply (newInputs st (callWritten σ st info) input))
      (w.supply (newInputs st (callWritten σ st info) input)) :=
    (Alike.supply v newInputs_fresh).trans (h.trans (Alike.supply w newInputs_fresh).symm)
  refine below.grown wf made.wf.wellFormed made.rooted.adds.nodes fun n mem no => .inl fun memo => ?_
  rcases callWritten_made st info n mem with old | computed | ⟨old, before, src, row, kind⟩
  · exact (Bool.false_ne_true (no.symm.trans (has_of_mem old))).elim
  · exact evalNode_computed below.place below.took memo _ n computed
  · refine evalNode_owned below.place below.took memo _ n (by rw [kind]; rfl) ?_
    exact (newInputs_own made.wf v mem no kind).trans (newInputs_own made.wf w mem no kind).symm

/-- What a call's return asks of the followed parameters, from one valuation to
another that agrees with it on the state of the arguments. -/
theorem Alike.returnCuts (laws : StateLaws σ) {row : List RowEntry} {alive : String → Prop} {st : State σ}
    {info : CallInfo σ} {v w : SValuation} {a b : ArrivalAt σ} (h : Alike st v w) (wf : st.WellFormed = true)
    (formed : info.formedIn st = true) (cuts : ReturnCuts row alive st info w a b) :
    ReturnCuts row alive st info v a b := by
  have chosen : ∀ e, chosenTargets st v e = chosenTargets st w e := fun e => by
    unfold chosenTargets
    rw [h.selected, h.same]
  have path : ∀ r ref z, pathOf st v r ref z = pathOf st w r ref z := fun r ref z => by
    unfold pathOf
    rw [h.place, h.same]
  refine ⟨fun r d x formal cap e mem cat param cut z at_ p other => ?_,
    fun r d x old new ty formal tracked cap root entry ver ne => ?_, fun op is t mem d x formal cap p q at_ => ?_⟩
  · obtain ⟨e', he, t, ps, one, places, rest⟩ := other
    rw [chosen] at one
    rw [h.rowPlaces] at places
    exact cuts.apart r d x formal cap e mem cat param cut z at_ p ⟨e', he, t, ps, one, places, rest⟩
  · rw [(h.written laws wf formed _).same, h.same] at ne
    obtain ⟨there, each⟩ := cuts.changed r d x old new ty formal tracked cap root entry ver ne
    refine ⟨there, fun y held p at_ => ?_⟩
    rw [h.same] at held
    obtain ⟨e, he, t, ps, one, places, root, z, hz, eq⟩ := at_
    rw [chosen] at one
    rw [h.rowPlaces] at places
    rw [path] at eq
    exact each y held p ⟨e, he, t, ps, one, places, root, z, hz, eq⟩
  · rw [h.window, h.same] at at_
    exact cuts.window op is t mem d x formal cap p q at_

/-- A call that returned under the valuation the arguments pin returned under
each one the path admits. -/
theorem Pinned.calls (laws : StateLaws σ) {row : List RowEntry} {alive : String → Prop} {st : State σ}
    {info : CallInfo σ} {a b : ArrivalAt σ} {args : SValuation → Prop} {c : SValuation}
    {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting} (pinned : Pinned st a args c)
    (wf : st.WellFormed = true) (formed : info.formedIn st = true) (back : CallReturned σ st info c a b params result)
    (passed : ReturnArgs σ st info c params) (cuts : ReturnCuts row alive st info c a b) :
    ∀ v, args v → CoversUnder σ st a v → CallReturned σ st info v a b params result ∧
      ReturnArgs σ st info v params ∧ ReturnCuts row alive st info v a b := fun _ given cover =>
  have one := pinned.alike wf given cover
  ⟨one.returned back, one.arguments passed, one.returnCuts laws wf formed cuts⟩

end Kernel.StateProof

namespace Kernel.SiteEdges

open StateProof DescribeProof DescribeProof.Returns CallProof ReferentVersions
open StateProof.CallWrites (chosenTargets)
open ClauseReads (ReturnShape)

/-! ## What a user gives of a return -/

/-- The places a call's row writes under one valuation: each entry has one
target, the store changed below those places alone and kept what is above them,
and each is the caller's to write and apart from what its other roots read,
before the call and after it. -/
structure PlacesWritten {σ : StateSetting} (st : State σ) (info : CallInfo σ) (c : SValuation) (a b : ArrivalAt σ) :
    Prop where
  one : ∀ w ∈ callWrites σ info st.canon, ∃ t qs, chosenTargets st c w = [t] ∧
    rowPlaces σ st c a.store w.1 t w.2 = some qs
  edits : KeptOutside (fun _ => True) (Returns.Listed (callPlaces σ st info c a.store)) a.store b.store
  separate : ∀ w ∈ callPlaces σ st info c a.store, ∀ v ∈ callPlaces σ st info c a.store,
    v.2.covers w.2 = true → v.1 = w.1
  shapes : ∀ w ∈ callPlaces σ st info c a.store, ∀ i < w.2.path.length,
    ParentAt a.store ⟨w.2.root, w.2.path.take i⟩
  apart : ∀ w ∈ callPlaces σ st info c a.store, attributedWrite st a w.1 w.2 = true ∧
    PlaceApart st a w.1 w.2 (atCall := true) ∧ PlaceApart st b w.1 w.2 (atCall := true)

/-- The values a call's comparison, its clauses and the state after it read,
under one valuation. A call of a row of the operation table ran as its row
says. -/
structure ValuesRead {σ : StateSetting} (st : State σ) (info : CallInfo σ) (c : SValuation) (a b : ArrivalAt σ)
    (params : List (RootEntry σ.toRelSetting)) (result : RootEntry σ.toRelSetting) : Prop where
  compared : callCompared σ st info c a.store params = true
  shown : shownAlike σ st c a b (callPlaces σ st info c a.store) = true
  lookups : lookupsKept st a b (callPlaces σ st info c a.store) = true
  clauses : CallReadSources σ st info c (returnFrame σ params result a.store b.store b.history)
  typed : StoreTyped σ st b
  table : ∀ op, σ.rowOp info.callee = some op →
    rowExecuted σ info.callee params result a.store b.store = true ∧ rowAgrees σ st info c a b params = true

variable {src : Source} {st : SiteState src} {info : CallInfo (siteStateSetting src)}
  {a b : ArrivalAt (siteStateSetting src)} {params : List (RootEntry (siteStateSetting src).toRelSetting)}
  {result : RootEntry (siteStateSetting src).toRelSetting} {c : SValuation}

/-- Any call of a site's member returned, under every valuation its arguments
admit, where the places it wrote and the values read are given under one. -/
theorem site_returned (laws : StateLaws (siteStateSetting src)) {row : List RowEntry} {alive : String → Prop}
    {args : SValuation → Prop} (pinned : Pinned st a args c) (wf : st.WellFormed = true)
    (formed : info.formedIn st = true) (same : a.sameBut b) (written : PlacesWritten st info c a b)
    (read : ValuesRead st info c a b params result) (passed : ReturnArgs _ st info c params)
    (cuts : ReturnCuts row alive st info c a b) :
    ∀ v, args v → CoversUnder _ st a v → CallReturned _ st info v a b params result ∧
      ReturnArgs _ st info v params ∧ ReturnCuts row alive st info v a b :=
  have around := ancestors written.edits written.separate written.shapes
  pinned.calls laws wf formed
    (assembled same read.compared
      (fun p free => written.edits.apart (q := p) trivial (by
        rintro q ⟨x, listed⟩
        exact Bool.eq_false_iff.mpr (free (x, q) listed)))
      written.one
      (fun w mem => ⟨(written.apart w mem).1, (written.apart w mem).2.1, (written.apart w mem).2.2, around w mem⟩)
      read.shown read.lookups read.clauses read.typed (constants_kept a) read.table)
    passed cuts

/-- What the callee promises holds at the return in a site's member, where it
holds in the frame of the callee's own exit (`CalleeEnds.derived`) and the two
frames agree on what the clauses read through each reference. -/
theorem site_guaranteed (laws : StateLaws (siteStateSetting src)) (shape : ReturnShape info)
    (passed : ReturnArgs _ st info c params)
    (named : result.name = info.contract.result ∧ result.ty = info.resultTy) (value : ∃ w, result.held = .owned w)
    (typed : typedHeld _ result.held result.ty = true) {entered left : Store}
    {hist : (siteStateSetting src).History}
    (agree : ∀ e ∈ params, ((siteStateSetting src).referent e.ty).isSome = true → info.readsThrough e.name →
      (siteStateSetting src).refValid hist e.root = (siteStateSetting src).refValid b.history e.root ∧
        FramesAlike.HeldAgree entered a.store e.held ∧ FramesAlike.HeldAgree left b.store e.held)
    (ends : PostconditionsAtReturn _ info (returnFrame _ params result entered left hist) ∧
      InvariantsAtReturn _ info (returnFrame _ params result entered left hist)) :
    ResultEntry _ info result ∧
      PostconditionsAtReturn _ info (returnFrame _ params result a.store b.store b.history) ∧
      InvariantsAtReturn _ info (returnFrame _ params result a.store b.store b.history) :=
  have none_ : ∀ s t : Store, ConstantsKept (siteStateSetting src).toRelSetting s t := fun _ _ x _ _ is =>
    absurd (is.symm.trans (no_constants x)) (Option.some_ne_none _)
  CalleeEnds.ends_moved laws (fun x _ _ is => absurd (is.symm.trans (no_constants x)) (Option.some_ne_none _)) shape
    passed named value typed (none_ _ _) (none_ _ _) agree ends

end Kernel.SiteEdges
