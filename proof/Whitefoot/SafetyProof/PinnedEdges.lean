module

public import Whitefoot.SafetyProof.StatePath
public import Whitefoot.StateProof.Pinned

/-! # What one valuation gives of an edge, for every valuation the path admits

`Pinned` says that every valuation a path admits at an arrival gives the state
there the contents that one valuation gives it. Here it is carried over the
edges that are no list of acts: an activation's entry, a loop's header, a call's
return and the measures that close a state. Each node such an edge makes is
computed from older ones, has its own value given by the edge, or is what the
store holds at a root (`State.settled`). `Alike` carries the evidence of an edge
from the one valuation to the others. No lemma concludes that a state covers an
arrival. -/

@[expose] public section


namespace Kernel.StateProof
open Extend FollowsProof ReferentVersions
open Iterations (formalParts_of)

variable {σ : StateSetting}

/-! ## The nodes an edge makes -/

/-- Whether a node's content reads a valuation's contents at its own name alone,
and no content of a version with no cases. -/
def NodeKind.named : NodeKind → Bool
  | .ver .base => false
  | _ => true

/-- Whether a node is a version that is the value `x`. -/
def NodeKind.copies (x : String) : NodeKind → Bool
  | .ver (.value y) => y == x
  | _ => false

theorem evalNode_owned {v w : SValuation} (place : v.place = w.place) (took : v.took = w.took)
    (memo : List (String × Option Held)) (tyOf : String → Option σ.Ty) (n : SNode σ)
    (kind : NodeKind.named n.kind = true) (own : v.own n.name = w.own n.name) :
    evalNode σ v memo tyOf n = evalNode σ w memo tyOf n := by
  obtain ⟨b, o, t, p⟩ := v
  obtain ⟨b', o', t', p'⟩ := w
  obtain rfl : p = p' := place
  obtain rfl : t = t' := took
  have given : ∀ r : RefTarget, r.given σ ⟨b, o, t, p⟩ memo tyOf n.name = r.given σ ⟨b', o', t, p⟩ memo tyOf n.name :=
    fun r => given_congr r rfl own (fun _ _ => rfl) (fun _ _ => rfl)
  change o n.name = o' n.name at own
  obtain ⟨name, k, ty⟩ := n
  dsimp only at own given
  cases k with
  | val s => cases s <;> first | rfl | (unfold evalNode nodeContent; simp only [own, given] <;> rfl)
  | ver s =>
    cases s with
    | base => cases kind
    | _ => first | rfl | (unfold evalNode nodeContent; simp only [own] <;> rfl)

/-- Whether an ordinary root shows a node: its version is the node or the value
the node is, and the one valuation gives the node what the store holds there. -/
def State.showsNode (T : State σ) (a : ArrivalAt σ) (c : SValuation) (x : String) : Bool :=
  T.roots.any fun r => (T.formal? r.1).isNone &&
    ((r.2 == x || T.nodes.any fun m => m.name == r.2 && NodeKind.copies x m.kind) &&
      sameHeld (contentIn (evalAll σ c T) x) ((a.place r.1).bind a.store.get?))

theorem shows_same {T : State σ} {a : ArrivalAt σ} {c w : SValuation} {x : String} (wf : T.WellFormed = true)
    (h : State.showsNode T a c x = true) (cover : CoversUnder σ T a w) :
    contentIn (evalAll σ w T) x = contentIn (evalAll σ c T) x := by
  obtain ⟨r, mem, h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none] at h
  obtain ⟨plain, at_, held⟩ := h
  obtain ⟨p, place, agree⟩ := cover.2.2.2.1 r mem
  unfold RootAgreement at agree
  rw [plain] at agree
  rw [place, Option.bind_some] at held
  refine Eq.trans ?_ (sameHeld_eq held).symm
  refine Eq.trans ?_ agree.1.symm
  rcases at_ with same | copy
  · rw [eq_of_beq same]
  · obtain ⟨m, node, copy⟩ := List.any_eq_true.1 copy
    obtain ⟨name, copy⟩ := Bool.and_eq_true_iff.1 copy
    obtain ⟨once, older, _, _⟩ := wf_parts wf
    have content := fold_content w T.tyOf T.nodes once older m node
    rw [← eq_of_beq name]
    refine Eq.trans ?_ content.symm
    obtain ⟨_, kind, _⟩ := m
    cases kind with
    | val => cases copy
    | ver s =>
      cases s with
      | value y => rw [← eq_of_beq (show (y == x) = true from copy)]; rfl
      | _ => cases copy

/-- Whether a node is the entry version of a formal's referent, and the one
valuation gives it what the entry store holds where the parameter's reference
leads. -/
def State.showsEntry (T : State σ) (a : ArrivalAt σ) (c : SValuation) (n : SNode σ) : Bool :=
  (match n.kind with | .ver .base => true | _ => false) &&
    T.roots.any fun r => (T.formal? r.1).any fun d => entryVerName r.1 == n.name &&
      (T.roots.any (fun s => s.1 == d.parameter && s.2 == entryVerName d.parameter) &&
        ((T.formal? d.parameter).isNone &&
          sameHeld (contentIn (evalAll σ c T) n.name)
            ((((a.place d.parameter).bind a.store.get?).bind (captureContents a.entry)).map Held.owned)))

theorem entry_same (laws : StateLaws σ) {T : State σ} {a : ArrivalAt σ} {c w : SValuation} {n : SNode σ}
    (wf : T.WellFormed = true) (node : n ∈ T.nodes) (h : State.showsEntry T a c n = true)
    (cover : CoversUnder σ T a w) : contentIn (evalAll σ w T) n.name = contentIn (evalAll σ c T) n.name := by
  obtain ⟨kind, h⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨⟨r, ver⟩, mem, h⟩ := List.any_eq_true.1 h
  obtain ⟨d, formal, h⟩ := (Option.any_eq_true _ _).1 h
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  obtain ⟨name, param, plain, held⟩ := h
  obtain ⟨⟨s, e⟩, among, same⟩ := List.any_eq_true.1 param
  obtain ⟨one, two⟩ := Bool.and_eq_true_iff.1 same
  obtain rfl : s = d.parameter := eq_of_beq one
  obtain rfl : e = entryVerName d.parameter := eq_of_beq two
  obtain ⟨p, _, agree⟩ := cover.2.2.2.1 _ mem
  unfold RootAgreement at agree
  dsimp only at agree formal
  rw [formal] at agree
  obtain ⟨x, _, F⟩ := formalParts_of laws agree
  obtain ⟨q, place, ordinary⟩ := cover.2.2.2.1 _ among
  unfold RootAgreement at ordinary
  dsimp only at ordinary place
  rw [plain] at ordinary
  have stored : a.store.get? q = some x := ordinary.1.trans F.parameter
  rw [place, Option.bind_some, stored, Option.bind_some, ← F.snapshot] at held
  refine Eq.trans ?_ (sameHeld_eq held).symm
  have name : entryVerName r = n.name := eq_of_beq name
  rw [name]
  obtain ⟨once, older, _, _⟩ := wf_parts wf
  have content : contentIn (evalAll σ w T) n.name = (w.base n.name).map Held.owned := by
    refine (fold_content w T.tyOf T.nodes once older n node).trans ?_
    obtain ⟨_, k, _⟩ := n
    cases k with
    | val => cases kind
    | ver s => cases s <;> first | rfl | cases kind
  unfold contentValue
  rw [content]
  cases w.base n.name <;> rfl

/-- Whether each node of `T` that `st` has not is computed, has its own value
given, has its content given, or is shown by a root. -/
def State.settled (T st : State σ) (a : ArrivalAt σ) (c : SValuation) (owned : String → Bool) (fixed : List String) :
    Bool :=
  T.nodes.all fun n => st.has n.name || (NodeKind.computed n.kind || (NodeKind.named n.kind && owned n.name ||
    (fixed.contains n.name || (State.showsNode T a c n.name || State.showsEntry T a c n))))

/-- A larger state is pinned where the smaller one's nodes are, and the edge
settles the others. -/
theorem Pinned.settle (laws : StateLaws σ) {st T : State σ} {a : ArrivalAt σ} {out : SValuation → Prop}
    {c : SValuation} {owned : String → Bool} {fixed : List String} (wf : st.WellFormed = true)
    (wfT : T.WellFormed = true) (sub : ∀ n ∈ st.nodes, n ∈ T.nodes) (place : c.place = a.place) (took : c.took = a.took)
    (old : ∀ w, out w → CoversUnder σ T a w → Alike st w c)
    (own : ∀ w, out w → ∀ x, owned x = true → w.own x = c.own x)
    (content : ∀ w, out w → ∀ x ∈ fixed, contentIn (evalAll σ w T) x = contentIn (evalAll σ c T) x)
    (all : State.settled T st a c owned fixed = true) : Pinned T a out c := by
  refine ⟨place, took, fun w from_ cover => ?_⟩
  have one := old w from_ cover
  have next : Alike T w c := one.grown wf wfT sub fun n mem new => by
    have h := List.all_eq_true.1 all n mem
    rw [new, Bool.false_or] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with made | ⟨kind, name⟩ | fix | shown | entry
    · exact .inl fun memo => evalNode_computed one.place one.took memo _ n made
    · exact .inl fun memo => evalNode_owned one.place one.took memo _ n kind (own w from_ _ name)
    · exact .inr (content w from_ _ (List.contains_iff_mem.1 fix))
    · exact .inr (shows_same wfT shown cover)
    · exact .inr (entry_same laws wfT mem entry cover)
  exact fun n _ => by rw [next.same]

theorem Alike.down {st T : State σ} {v w : SValuation} (h : Alike T v w) (wf : st.WellFormed = true)
    (wfT : T.WellFormed = true) (sub : ∀ n ∈ st.nodes, n ∈ T.nodes) : Alike st v w :=
  ⟨h.place, h.took, evalAll_kept (wellFormed_iff.mp wf)
    (Identities.keeps_down wf wfT sub fun n _ => by rw [h.same])⟩

/-! ## The edges -/

/-- The measures that close a state are computed. -/
theorem Pinned.close (laws : StateLaws σ) {st : State σ} {a : ArrivalAt σ} {out : SValuation → Prop} {c : SValuation}
    (wf : st.WellFormed = true) (h : Pinned st a out c)
    (all : State.settled st.readMeasures st a c (fun _ => false) [] = true) : Pinned st.readMeasures a out c := by
  have more := readMeasures_more laws (wellFormed_iff.mp wf)
  exact .settle (owned := fun _ => false) (fixed := []) laws wf more.wf.wellFormed more.quiet.adds.nodes h.place h.took
    (fun w from_ cover => h.alike wf from_ (FormsProof.covers_down laws wf cover))
    (fun _ _ _ no => absurd no Bool.false_ne_true) (fun _ _ _ no => absurd no List.not_mem_nil) all

/-- The state at an activation's entry is pinned by the store alone. -/
theorem Pinned.entry (laws : StateLaws σ) {T : State σ} {a : ArrivalAt σ} {c : SValuation}
    (none_ : ({} : State σ).WellFormed = true) (wf : T.WellFormed = true) (place : c.place = a.place)
    (took : c.took = a.took) (all : State.settled T {} a c (fun _ => false) [] = true) :
    Pinned T a (fun _ => True) c :=
  .settle (owned := fun _ => false) (fixed := []) laws none_ wf (fun _ no => absurd no List.not_mem_nil) place took
    (fun _ _ cover => ⟨cover.2.1.trans place.symm, cover.1.trans took.symm, rfl⟩)
    (fun _ _ _ no => absurd no Bool.false_ne_true) (fun _ _ _ no => absurd no List.not_mem_nil) all

/-- The value a counted loop's binder has at an arrival, read off the store. -/
def HeaderInfo.counterValue (h : HeaderInfo) (a : ArrivalAt σ) : List (String × Option Held) :=
  h.counted.toList.map fun k => (k.value, (a.place k.root).bind a.store.get?)

/-- The valuation at a loop's header: the one on the edge there, with what the
store holds of each root the loop overlays. -/
def HeaderInfo.pinnedAt (h : HeaderInfo) (enter : State σ) (a : ArrivalAt σ) (c : SValuation) : SValuation :=
  (c.supply (HeaderInfo.counterValue h a)).supply (h.rootValues enter a)

/-- Whether a header names a node of the entering state anew. -/
def HeaderInfo.renames (h : HeaderInfo) (enter : State σ) (a : ArrivalAt σ) (x : String) : Bool :=
  ((h.rootValues enter a).lookup x).isSome || ((HeaderInfo.counterValue h a).lookup x).isSome

/-- A loop's header is pinned at the first arrival and at a later one alike. -/
theorem Pinned.header (laws : StateLaws σ) {enter input T : State σ} {h : HeaderInfo} {a : ArrivalAt σ}
    {out : SValuation → Prop} {c : SValuation} (wf : enter.WellFormed = true) (wfIn : input.WellFormed = true)
    (within : ∀ n ∈ enter.nodes, n ∈ input.nodes) (pinned : Pinned input a out c) (wfT : T.WellFormed = true)
    (sub : ∀ n ∈ enter.nodes, n ∈ T.nodes)
    (fresh : (enter.nodes.all fun n => !HeaderInfo.renames h enter a n.name) = true)
    (all : State.settled T enter a (HeaderInfo.pinnedAt h enter a c)
      (fun x => ((h.rootValues enter a).lookup x).isSome) [] = true) :
    Pinned T a (FromHeader enter input h a out) (HeaderInfo.pinnedAt h enter a c) := by
  have free : ∀ n ∈ enter.nodes, (h.rootValues enter a).lookup n.name = none ∧
      (HeaderInfo.counterValue h a).lookup n.name = none := fun n mem => by
    have one := List.all_eq_true.1 fresh n mem
    simpa only [HeaderInfo.renames, Bool.not_or, Bool.and_eq_true, Bool.not_eq_true', Option.isSome_eq_false_iff,
      Option.isNone_iff_eq_none] using one
  refine .settle laws wf wfT sub pinned.place pinned.took (fun w from_ cover => ?_) (fun w from_ x some_ => ?_)
    (fun _ _ _ no => absurd no List.not_mem_nil) all
  · obtain ⟨v, given, before, keep, _⟩ := from_
    have one := (pinned.alike wfIn given before).down wf wfIn within
    refine Alike.trans ⟨cover.2.1.trans before.2.1.symm, cover.1.trans before.1.symm,
      evalAll_kept (wellFormed_iff.mp wf) keep⟩ (one.trans ((Alike.supply _ fun n mem => (free n mem).1).trans
        (Alike.supply c fun n mem => (free n mem).2)).symm)
  · obtain ⟨_, _, _, _, _, own⟩ := from_
    obtain ⟨y, found⟩ := Option.isSome_iff_exists.1 some_
    refine (own (x, y) (mem_of_lookup _ found)).trans ?_
    simp only [HeaderInfo.pinnedAt, SValuation.supply, found, Option.getD_some]

/-- Whether a name is a version that a call's writes make. -/
def CallInfo.regionNew (info : CallInfo σ) (st : State σ) (x : String) : Bool :=
  (callWritten σ st info).nodes.any fun n => n.name == x && (!st.has n.name &&
    match n.kind with | .ver (.region ..) => true | _ => false)

/-- The continuation of a call is pinned by the result and by what the store
holds of the written roots. -/
theorem Pinned.returned (laws : StateLaws σ) {st : State σ} {info : CallInfo σ} {a b : ArrivalAt σ}
    {args : SValuation → Prop} {c d : SValuation} {result : Held} (wf : st.WellFormed = true)
    (formed : info.formedIn st = true) (pinned : Pinned st a args c) (place : d.place = b.place)
    (took : d.took = b.took) (keeps : KeepsInputs st c d) (inputs : CallInputs st info b d)
    (res : contentIn (evalAll σ d (callContinuation σ st info)) info.result = some result)
    (all : State.settled (callContinuation σ st info) st b d (CallInfo.regionNew info st) [info.result] = true) :
    Pinned (callContinuation σ st info) b (FromCall st info a b result args) d := by
  have called := callContinuation_wf laws (wellFormed_iff.mp wf) formed
  refine .settle laws wf called.2.wellFormed called.1.nodes place took (fun w from_ cover => ?_)
    (fun w from_ x new => ?_) (fun w from_ x mem => ?_) all
  · obtain ⟨⟨v, given, before, keep⟩, _⟩ := from_
    have one := pinned.alike wf given before
    refine ⟨cover.2.1.trans place.symm, cover.1.trans took.symm, ?_⟩
    exact (evalAll_kept (wellFormed_iff.mp wf) keep).trans
      (one.same.trans (evalAll_kept (wellFormed_iff.mp wf) keeps).symm)
  · obtain ⟨n, node, h⟩ := List.any_eq_true.1 new
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨name, fresh, kind⟩ := h
    obtain rfl : n.name = x := eq_of_beq name
    split at kind
    · rename_i old before src row eq
      exact (from_.2.2 n node fresh old before src row eq).trans (inputs n node fresh old before src row eq).symm
    · cases kind
  · obtain rfl := List.mem_singleton.1 mem
    exact from_.2.1.trans res.symm

/-! ## The evidence of an edge, from one valuation to another -/

/-- States with the same nodes are evaluated alike. -/
theorem Alike.nodes {st T : State σ} {v w : SValuation} (h : Alike st v w) (same : T.nodes = st.nodes) :
    Alike T v w := by
  refine ⟨h.place, h.took, ?_⟩
  have ty : T.tyOf = st.tyOf := by
    funext x
    unfold State.tyOf State.node?
    rw [same]
  rw [evalAll_eq, evalAll_eq, ty, same]
  exact h.same

theorem withBinder_nodes (st : State σ) (h : HeaderInfo) (root : Option String) :
    (st.withBinder h root).nodes = st.nodes := by
  unfold State.withBinder
  split <;> rfl

section Evidence

variable {st : State σ} {v w : SValuation} (h : Alike st v w)
include h

theorem Alike.point (a : ArrivalAt σ) : pointFrame σ st v a = pointFrame σ st w a := by
  unfold pointFrame pointEntry
  rw [h.same, h.place]

theorem Alike.source (s : Store) (ref : String) (x : Held) (ty : σ.Ty) :
    SelectedSource σ st v s ref x ty = SelectedSource σ st w s ref x ty := by
  unfold SelectedSource
  simp only [h.selected, h.same, h.target]

theorem Alike.sources (a : ArrivalAt σ) (us : List ReadUse) : ReadSources σ st v a us = ReadSources σ st w a us := by
  unfold ReadSources
  simp only [h.point, h.source]

theorem Alike.untouched {a b : ArrivalAt σ} (kept : Untouched σ st w a b) : Untouched σ st v a b := by
  refine ⟨?_, kept.2⟩
  have eq : coverPlaces σ st v a = coverPlaces σ st w a := by
    unfold coverPlaces
    rw [h.same]
  unfold untouchedB
  rw [eq]
  exact kept.1

theorem Alike.rowPlaces (s : Store) (ref : String) (t : RefTarget) (row : RowRegion) :
    Kernel.rowPlaces σ st v s ref t row = Kernel.rowPlaces σ st w s ref t row := by
  unfold Kernel.rowPlaces heldWithin
  simp only [h.selected, h.same, h.place]

theorem Alike.callPlaces (info : CallInfo σ) (s : Store) :
    Kernel.callPlaces σ st info v s = Kernel.callPlaces σ st info w s := by
  unfold Kernel.callPlaces
  simp only [h.selected, h.same, h.rowPlaces]

theorem Alike.compared (info : CallInfo σ) (s : Store) (params : List (RootEntry σ.toRelSetting)) :
    callCompared σ st info v s params = callCompared σ st info w s params := by
  unfold callCompared
  simp only [h.placeUnder]

theorem Alike.window (memo : List (String × Option Held)) :
    TableTarget.place v memo = TableTarget.place w memo := by
  funext t
  unfold TableTarget.place
  simp only [h.selected, h.place]

theorem Alike.operand (memo : List (String × Option Held)) (tyOf : String → Option σ.Ty) :
    TableOperand.operand σ v memo tyOf = TableOperand.operand σ w memo tyOf := by
  have one : TableTarget.operand σ v memo tyOf = TableTarget.operand σ w memo tyOf := by
    funext t
    unfold TableTarget.operand
    simp only [h.window]
  funext x
  cases x with
  | value => rfl
  | ref ts => simp only [TableOperand.operand, one]

theorem Alike.gives (c : TableCall) (memo : List (String × Option Held)) (tyOf : String → Option σ.Ty) :
    c.gives σ v memo tyOf = c.gives σ w memo tyOf := by
  unfold TableCall.gives
  rw [h.operand]

theorem Alike.lacks (c : TableCall) (memo : List (String × Option Held)) (tyOf : String → Option σ.Ty) (k : Nat)
    (t : TableTarget) : c.lacks σ v memo tyOf k t = c.lacks σ w memo tyOf k t := by
  have one : TableOperand.picksOne v memo = TableOperand.picksOne w memo := by
    funext x
    cases x with
    | value => rfl
    | ref ts => simp only [TableOperand.picksOne, h.selected]
  unfold TableCall.lacks
  simp only [h.selected, one, h.place, h.window, h.gives]

theorem Alike.agrees (info : CallInfo σ) (a b : ArrivalAt σ) (params : List (RootEntry σ.toRelSetting)) :
    rowAgrees σ st info v a b params = rowAgrees σ st info w a b params := by
  unfold rowAgrees
  simp only [leadsBelow, h.same, h.selected, h.lacks, h.gives, h.window, h.callPlaces]

/-- A call that returned under one valuation returned under the other. -/
theorem Alike.returned {info : CallInfo σ} {a b : ArrivalAt σ} {params : List (RootEntry σ.toRelSetting)}
    {result : RootEntry σ.toRelSetting} (back : CallReturned σ st info w a b params result) :
    CallReturned σ st info v a b params result := by
  have shown : ∀ ps, shownAlike σ st v a b ps = shownAlike σ st w a b ps := by
    intro ps
    unfold shownAlike
    rw [h.same]
  have reads : ∀ f, CallReadSources σ st info v f = CallReadSources σ st info w f := by
    intro f
    unfold CallReadSources ReturnReadSource ReturnSelectionSource
    simp only [h.source]
  unfold CallReturned ReturnWith at back ⊢
  simp only [h.compared, h.selected, h.same, h.rowPlaces, h.callPlaces, shown, reads, h.agrees]
  exact back

theorem Alike.arguments {info : CallInfo σ} {params : List (RootEntry σ.toRelSetting)}
    (passed : ReturnArgs σ st info w params) : ReturnArgs σ st info v params := by
  unfold ReturnArgs at passed ⊢
  rw [h.same]
  exact passed

end Evidence

theorem Alike.headerCuts {alive : String → Prop} {row : List RowEntry} {enter input : State σ} {h : HeaderInfo} {nexts : List (State σ)}
    {a : ArrivalAt σ} {v w : SValuation} (one : Alike enter v w) (two : Alike input v w)
    (cuts : HeaderCuts row alive enter input h nexts a w) : HeaderCuts row alive enter input h nexts a v where
  stored := by
    rw [two.same]
    exact cuts.stored
  partly := cuts.partly
  cuts := by
    rw [one.same]
    exact cuts.cuts

/-- What a clause reads is there under every admitted valuation where it is
under the one that stands for them. -/
theorem Pinned.available {T : State σ} {a : ArrivalAt σ} {out : SValuation → Prop} {c : SValuation} {ss : List Stated}
    (h : Pinned T a out c) (wf : T.WellFormed = true)
    (formed : ∀ s ∈ ss, ∃ ctx k, statedFailure σ.toRelSetting ctx k s = none)
    (sources : ReadSources σ T c a (ss.flatMap Stated.readUses)) : ReadsAvailable σ T a ss out :=
  ⟨formed, fun _ given cover => by
    rw [(h.alike wf given cover).sources]
    exact sources⟩

/-- A header that summarizes no reference asks nothing of its inputs. -/
theorem no_summaries {enter input : State σ} {h : HeaderInfo} (none_ : h.summaries = []) (v : SValuation)
    (a : ArrivalAt σ) : SummaryInputs σ enter input h v a := by
  refine ⟨fun _ => none, ?_⟩
  unfold SummaryHolds summaryAgreement
  simp only [none_, List.all_nil]

/-- A state with no formal's referent asks nothing of a call's return. -/
theorem no_formal_cuts {alive : String → Prop} {row : List RowEntry} {st : State σ} {info : CallInfo σ} {v : SValuation} {a b : ArrivalAt σ}
    (none_ : ∀ r, st.formal? r = none) : ReturnCuts row alive st info v a b where
  apart := fun r _ _ formal => by
    rw [none_ r] at formal
    cases formal
  changed := fun r _ _ _ _ _ formal => by
    rw [none_ r] at formal
    cases formal
  window := fun _ _ t _ _ _ formal => by
    rw [none_ t.src.root] at formal
    cases formal

end Kernel.StateProof
