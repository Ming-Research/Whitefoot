import Fixtures.EntryReturnChecks
import Fixtures.PinnedActs
import Whitefoot.DescribeProof.ClauseReads.AtHeader
import Whitefoot.SafetyProof.PinnedEdges
import Whitefoot.SafetyProof.StatePath

/-!
# What a loop's header reads of an arrival, checked at one valuation

`enteredB` and `repeatedB` check `LoopEntered` and `LoopRepeated` of a loop that
states no invariant and summarizes no reference. Of what an iteration keeps they
check the parts the header does not list, against the visit before it. A root the
header lists must be listed as a whole or by all of its elements (`coarse`), so
that the header takes the later content whatever the earlier one was.
-/

namespace PathInstances

open Kernel StateProof ReferentVersions StatementInstances EntryReturnInstances

variable {σ : StateSetting}

/-! ## The parts a loop leaves as they were -/

/-- A changed place whose overlay takes the whole of the later content. -/
def coarse (σ : StateSetting) (projected : Bool) (ty : σ.Ty) (c : ChangedPlace) : Bool :=
  c.word.isNone && (c.above.isNone && match c.path with
    | [] => true
    | [.index _] => (σ.element ty).isSome && (slotsBelow σ projected ty).isEmpty
    | _ => false)

theorem overlayPlace_coarse {projected : Bool} {ty : σ.Ty} {c : ChangedPlace} (h : coarse σ projected ty c = true)
    (o x : Owned) : overlayPlace σ projected o x ty c = x := by
  have take : takeFrom x o [] = x := by simp [takeFrom, Owned.takePart, Owned.at?, unmapped_nil]
  obtain ⟨path, word, above⟩ := c
  simp only [coarse, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  obtain ⟨rfl, rfl, h⟩ := h
  have rooms : ({ path := path } : ChangedPlace).roomsIn σ projected o ty = [] := rfl
  have parts : ({ path := path } : ChangedPlace).partsIn σ projected o ty = [[]] := by
    cases path with
    | nil => rfl
    | cons s rest =>
      cases rest with
      | cons => cases s <;> cases h
      | nil =>
        cases s with
        | index t =>
          obtain ⟨element, below⟩ := Bool.and_eq_true_iff.1 h
          obtain ⟨el, element⟩ := Option.isSome_iff_exists.1 element
          simp [ChangedPlace.partsIn, ChangedPlace.fromEach, ChangedPlace.partsFrom, wildParts, element,
            List.isEmpty_iff.1 below]
        | _ => cases h
  unfold overlayPlace
  rw [rooms, parts]
  exact take

theorem headerOverlay_coarse {projected : Bool} {ty : σ.Ty} :
    ∀ {pats : List ChangedPlace}, pats.any (coarse σ projected ty) = true →
      ∀ o x, headerOverlay σ projected o x ty pats = x
  | [], h => by cases h
  | c :: cs, h => by
    intro o x
    rw [List.any_cons, Bool.or_eq_true] at h
    show headerOverlay σ projected (overlayPlace σ projected o x ty c) x ty cs = x
    rcases h with h | h
    · rw [overlayPlace_coarse h]
      exact headerOverlay_self projected x ty cs
    · exact headerOverlay_coarse h _ _

/-- The overlay of the listed places gives the later content, whatever the
content it is laid on: a coarse place takes all of it, and where nothing is
listed the two contents are the same. -/
def overlaysB (σ : StateSetting) (projected : Bool) (ty : σ.Ty) (pats : List ChangedPlace) (o x : Owned) : Bool :=
  pats.any (coarse σ projected ty) || pats.isEmpty && sameHeld (some (.owned o)) (some (.owned x))

theorem overlaysB_sound {projected : Bool} {ty : σ.Ty} {pats : List ChangedPlace} {o x : Owned}
    (h : overlaysB σ projected ty pats o x = true) :
    headerOverlay σ projected o x ty pats = x ∧ ∀ o0,
      headerOverlay σ projected o0 x ty pats = x ∨ o = x ∧ headerOverlay σ projected o0 x ty pats = o0 ∧
        headerOverlay σ projected o0 o ty pats = o0 := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact ⟨headerOverlay_coarse h o x, fun o0 => .inl (headerOverlay_coarse h o0 x)⟩
  · obtain ⟨none_, same⟩ := Bool.and_eq_true_iff.1 h
    obtain rfl := List.isEmpty_iff.1 none_
    have eq : o = x := by
      have eq := sameHeld_eq same
      cases eq
      rfl
    exact ⟨eq, fun o0 => .inr ⟨eq, rfl, rfl⟩⟩

/-- `UnwrittenKept` of two visits that read the same places and entry store. Of a
referent the state observes nothing of, no content is compared. -/
def unwrittenB (enter : State σ) (h : HeaderInfo) (a b : ArrivalAt σ) : Bool :=
  enter.roots.all fun r => (a.place r.1).all fun p =>
    match enter.formal? r.1 with
    | some d => (a.capture d).any fun ref => (enter.tyOf r.2).any fun ty =>
        (captureContents a.store ref).any fun o => (captureContents b.store ref).any fun x =>
          (observedEach enter d (a.inputs d) a.entry ty (some x)).isEmpty ||
            overlaysB σ (enter.projectionOf r.1).isSome ty (h.placesOf r.1) o x
    | none =>
      match a.store.get? p, b.store.get? p, enter.tyOf r.2 with
      | some (.owned o), some (.owned x), some ty =>
        overlaysB σ (enter.projectionOf r.1).isSome ty (h.placesOf r.1) o x
      | x, y, _ => sameHeld x y

theorem unwrittenB_sound (constants : ∀ x, σ.constant x = none) {enter : State σ} {h : HeaderInfo} {a b : ArrivalAt σ}
    (place : b.place = a.place) (entry : b.entry = a.entry) (ok : unwrittenB enter h a b = true) :
    UnwrittenKept σ enter h a b := by
  refine ⟨fun r _ => by rw [place], entry, fun x _ _ known => ?_, ?_⟩
  · rw [show σ.toRelSetting.constant x = none from constants x] at known
    cases known
  intro r mem p at_
  have one := List.all_eq_true.1 ok r mem
  rw [at_, Option.all_some] at one
  cases formal : enter.formal? r.1 with
  | some d =>
    simp only [formal] at one ⊢
    obtain ⟨ref, cap, one⟩ := any_some one
    obtain ⟨ty, type, one⟩ := any_some one
    obtain ⟨o, before, one⟩ := any_some one
    obtain ⟨x, after, one⟩ := any_some one
    refine ⟨ref, ty, cap, type, ?_⟩
    simp only [before, after]
    rcases Bool.or_eq_true_iff.1 one with unseen | one
    · have none_ (w w' : Option Owned) : observedEach enter d (a.inputs d) a.entry ty w =
          observedEach enter d (a.inputs d) a.entry ty w' :=
        (observedEach_nil (List.isEmpty_iff.1 unseen)).trans (observedEach_nil (List.isEmpty_iff.1 unseen)).symm
      exact ⟨.inl rfl, none_ _ _, fun _ _ _ _ _ _ => none_ _ _⟩
    obtain ⟨over, every⟩ := overlaysB_sound one
    refine ⟨.inl rfl, congrArg (fun z => observedEach enter d (a.inputs d) a.entry ty (some z)) over, ?_⟩
    intro _ _ o0 eq eq' old
    cases eq
    cases eq'
    rcases every o0 with all | ⟨same, _⟩
    · exact congrArg (fun z => observedEach enter d (a.inputs d) a.entry ty (some z)) all
    · subst same
      exact old
  | none =>
    simp only [formal] at one ⊢
    generalize a.store.get? p = before at one ⊢
    generalize b.store.get? p = after at one ⊢
    generalize enter.tyOf r.2 = type at one ⊢
    rcases before with _ | o | _ | _ <;> rcases after with _ | x | _ | _ <;> rcases type with _ | ty <;>
      first
        | exact Or.inl (sameHeld_eq one)
        | (obtain ⟨over, every⟩ := overlaysB_sound one
           refine ⟨over, fun o0 old => ?_⟩
           rcases every o0 with all | ⟨same, _, _⟩
           · exact all
           · subst same
             exact old)

/-- `NextBinder` of two visits. -/
def nextB (enter : State σ) (h : HeaderInfo) (a b : ArrivalAt σ) : Bool :=
  h.counted.all fun k => (a.place k.root).any fun p => (enter.names.lookup k.upper).any fun ru =>
    (a.place ru).any fun q =>
    match a.store.get? p, a.store.get? q with
    | some (.owned (.int bits sg z)), some (.owned (.int _ _ zu)) =>
      sameHeld (b.store.get? p) (some (.owned (.int bits sg (z + 1)))) && (decide (z < zu) &&
        h.writes.all fun w => decide (some w.1 ≠ enter.names.lookup k.lower ∧ some w.1 ≠ enter.names.lookup k.upper))
    | _, _ => false

theorem nextB_sound {enter : State σ} {h : HeaderInfo} {a b : ArrivalAt σ} (ok : nextB enter h a b = true) :
    NextBinder enter h a b := by
  intro k known
  have one := ok
  unfold nextB at one
  rw [Option.mem_def.1 known, Option.all_some] at one
  obtain ⟨p, root, one⟩ := any_some one
  obtain ⟨ru, upper, one⟩ := any_some one
  obtain ⟨q, placed, one⟩ := any_some one
  split at one
  · rename_i bits sg z bu su zu now limit
    obtain ⟨next, one⟩ := Bool.and_eq_true_iff.1 one
    obtain ⟨less, writes⟩ := Bool.and_eq_true_iff.1 one
    exact ⟨p, bits, sg, z, root, now, sameHeld_eq next,
      ⟨ru, q, bu, su, zu, upper, placed, limit, of_decide_eq_true less⟩,
        fun w mem => of_decide_eq_true (List.all_eq_true.1 writes w mem)⟩
  · cases one

/-! ## What the header reads -/

/-- The roots of a loop's endpoints hold values. -/
def endpointsB (T : State σ) (h : HeaderInfo) (a : ArrivalAt σ) : Bool :=
  h.endpoints.all fun x => (T.names.lookup x).all fun r => (a.place r).any fun p => (a.store.get? p).any ownedB

theorem endpointsB_sound {T : State σ} {h : HeaderInfo} {a : ArrivalAt σ} (wf : T.WellFormed = true)
    (ok : endpointsB T h a = true) : ReadsHeld σ T a (T.valueReads h.endpoints) := by
  intro v covers
  refine ClauseReads.names_held wf covers fun x mem r found => ?_
  have one := List.all_eq_true.1 ok x mem
  rw [found, Option.all_some] at one
  obtain ⟨p, at_, one⟩ := any_some one
  obtain ⟨y, held, one⟩ := any_some one
  exact ⟨p, y, at_, held, fun _ _ _ _ _ => ownedB_sound one, fun h => by cases h⟩

/-- `HeaderCuts`, where the row names the whole of each parameter the loop
writes through and the parameter is no range. -/
def headerCutsB (row : List RowEntry) (enter input : State σ) (h : HeaderInfo) (a : ArrivalAt σ) (v : SValuation) :
    Bool :=
  enter.known.all fun (r, d) => !h.overlayRoots.contains r ||
    ((row.any fun e => decide (e.cat = .writes) && (decide (e.path.param = d.parameter) && e.path.steps.isEmpty)) &&
      (row.all fun e => !decide (e.cat = .writes) || (!decide (e.path.param = d.parameter) ||
        e.path.steps.isEmpty)) &&
      ((input.tyOf (entryVerName r)).all fun ty => (contentIn (evalAll σ v input) d.capture).all fun
        | .ref p _ => (ownedAt a.store p).any fun w => typedHeld σ (.owned w) ty
        | _ => false) &&
      (contentIn (evalAll σ v enter) d.capture).all fun
        | .ref p _ => (enter.rootVer r).all fun ver => (enter.tyOf ver).all fun ty =>
            (ownedAt a.store p).all fun x => σ.typed x ty
        | _ => false)

theorem headerCutsB_sound {row : List RowEntry} {enter input : State σ} {h : HeaderInfo} {nexts : List (State σ)}
    {a : ArrivalAt σ} {v : SValuation} (ok : headerCutsB row enter input h a v = true) :
    HeaderCuts row enter input h nexts a v := by
  have each (r : String) (d : FormalReads) (formal : enter.formal? r = some d) (listed : r ∈ h.overlayRoots) :
      ((row.any fun e => decide (e.cat = .writes) && (decide (e.path.param = d.parameter) && e.path.steps.isEmpty)) &&
        (row.all fun e => !decide (e.cat = .writes) || (!decide (e.path.param = d.parameter) ||
          e.path.steps.isEmpty)) &&
        ((input.tyOf (entryVerName r)).all fun ty => (contentIn (evalAll σ v input) d.capture).all fun
          | .ref p _ => (ownedAt a.store p).any fun w => typedHeld σ (.owned w) ty
          | _ => false) &&
        (contentIn (evalAll σ v enter) d.capture).all fun
          | .ref p _ => (enter.rootVer r).all fun ver => (enter.tyOf ver).all fun ty =>
              (ownedAt a.store p).all fun x => σ.typed x ty
          | _ => false) = true := by
    have known : (r, d) ∈ enter.known := by
      unfold State.formal? at formal
      split at formal
      · cases formal
      · exact StateProof.mem_of_lookup _ formal
    have one := List.all_eq_true.1 ok (r, d) known
    dsimp only at one
    rw [List.contains_iff_mem.2 listed, Bool.not_true, Bool.false_or] at one
    exact one
  constructor
  · intro r d formal listed ty x type content
    have one := each r d formal listed
    simp only [Bool.and_eq_true] at one
    have held := one.1.2
    rw [type, Option.all_some, content, Option.all_some] at held
    cases x with
    | ref p ks =>
      obtain ⟨w, at_, typed⟩ := any_some held
      exact ⟨w, at_, typed⟩
    | _ => cases held
  · intro r d formal listed _ ver ty x o w root type content _ now
    have one := each r d formal listed
    simp only [Bool.and_eq_true] at one
    obtain ⟨⟨⟨some_, whole⟩, _⟩, held⟩ := one
    rw [content, Option.all_some] at held
    cases x with
    | ref p ks =>
      change ownedAt a.store p = some w at now
      dsimp only at held
      rw [root, Option.all_some, type, Option.all_some, now, Option.all_some] at held
      obtain ⟨e, he, ok⟩ := List.any_eq_true.1 some_
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at ok
      obtain ⟨cat, name, steps⟩ := ok
      have below : ∀ f : RowEntry, f.path.steps = [] → f.path.below = [] := fun f none_ => by
        unfold RowPath.below
        rw [none_]
        rfl
      intro _
      refine .inr ⟨fun _ _ => ⟨[], ⟨⟨e, he, cat, name, p.below [], (below e steps).symm, rfl⟩, fun _ =>
        ⟨unmapped_nil o, w, ?_, held⟩⟩, List.nil_prefix⟩, fun _ f hf cat' name' cut z path => ?_⟩
      · change (ownedAt a.store p).bind _ = _
        rw [now, Option.bind_some]
        simp [Owned.at?]
      · have only := List.all_eq_true.1 whole f hf
        rw [decide_eq_true cat', decide_eq_true name', Bool.not_true, Bool.false_or, Bool.false_or] at only
        obtain ⟨eq, _⟩ := path
        rw [below f (List.isEmpty_iff.1 only)] at eq
        subst eq
        exact ⟨.nil _, .nil _⟩
    | _ => cases held

/-- What the header of a loop without invariants and summaries reads on the
edge that enters it. -/
def enteredB (row : List RowEntry) (enter : State σ) (h : HeaderInfo) (a : ArrivalAt σ) (v : SValuation) : Bool :=
  h.invariants.isEmpty && h.summaries.isEmpty && binderB h enter a false && endpointsB enter h a &&
    headerCutsB row enter enter h a v

private theorem none_available {T : State σ} {a : ArrivalAt σ} {h : HeaderInfo} (none_ : h.stated = [])
    (out : SValuation → Prop) : ReadsAvailable σ T a h.stated out := by
  rw [none_]
  exact ⟨fun _ mem => (List.not_mem_nil mem).elim, fun _ _ _ _ mem => (List.not_mem_nil mem).elim⟩

theorem enteredB_sound {row : List RowEntry} {derive : State σ → Obligation → Bool} {enter : State σ} {h : HeaderInfo}
    {nexts : List (State σ)} {a : ArrivalAt σ} {v : SValuation} {out : SValuation → Prop}
    (wf : enter.WellFormed = true) (pinned : Pinned enter a out v) (ok : enteredB row enter h a v = true) :
    LoopEntered row derive enter h nexts a out := by
  simp only [enteredB, Bool.and_eq_true, List.isEmpty_iff] at ok
  obtain ⟨⟨⟨⟨no, plain⟩, binder⟩, ends⟩, cuts⟩ := ok
  have none_ : h.stated = [] := by
    unfold HeaderInfo.stated
    rw [no]
    rfl
  refine ⟨binderB_sound binder, fun u _ _ => no_summaries plain u a, endpointsB_sound wf ends, ?_, ?_,
    none_available none_ _, fun u given cover => ?_⟩
  · rw [none_]
    exact fun _ _ => rfl
  · rw [none_]
    exact fun _ _ _ _ mem => (List.not_mem_nil mem).elim
  · have alike := pinned.alike wf given cover
    exact alike.headerCuts alike (headerCutsB_sound cuts)

/-- What it reads on the edge that ends an iteration, and what the iteration
kept of the visit before. -/
def repeatedB (row : List RowEntry) (enter input : State σ) (h : HeaderInfo) (prev a : ArrivalAt σ) (v : SValuation) :
    Bool :=
  h.invariants.isEmpty && h.summaries.isEmpty && binderB h enter a true && unwrittenB enter h prev a &&
    nextB enter h prev a && (h.counted.all fun k => (input.formal? k.next).isNone) &&
    endpointsB (nextBatchState input h) h a && headerCutsB row enter input h a v

theorem repeatedB_sound (constants : ∀ x, σ.constant x = none) {row : List RowEntry}
    {derive : State σ → Obligation → Bool} {enter input : State σ} {h : HeaderInfo} {nexts : List (State σ)}
    {prev a : ArrivalAt σ} {v : SValuation} {out : SValuation → Prop} (wfE : enter.WellFormed = true)
    (wf : input.WellFormed = true) (within : ∀ n ∈ enter.nodes, n ∈ input.nodes) (pinned : Pinned input a out v)
    (place : a.place = prev.place) (entry : a.entry = prev.entry) (took : a.took = prev.took)
    (ok : repeatedB row enter input h prev a v = true) :
    LoopRepeated row derive enter input h nexts prev a out := by
  simp only [repeatedB, Bool.and_eq_true, List.isEmpty_iff] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨no, plain⟩, binder⟩, kept⟩, next⟩, own⟩, ends⟩, cuts⟩ := ok
  have none_ : h.stated = [] := by
    unfold HeaderInfo.stated
    rw [no]
    rfl
  have batch : (nextBatchState input h).WellFormed = true := by
    refine ClauseReads.withBinder_wf wf h fun r found => ?_
    obtain ⟨k, known, rfl⟩ := Option.map_eq_some_iff.1 found
    rw [known, Option.all_some] at own
    exact Option.isNone_iff_eq_none.1 own
  refine ⟨unwrittenB_sound constants place entry kept, binderB_sound binder, nextB_sound next,
    fun j _ => by rw [took], fun u _ _ => no_summaries plain u a, ?_, ?_, none_available none_ _,
    fun u given cover => ?_⟩
  · rw [none_]
    exact endpointsB_sound batch ends
  · rw [none_]
    exact fun _ _ _ _ mem => (List.not_mem_nil mem).elim
  · have alike := pinned.alike wf given cover
    exact (alike.down wfE wf within).headerCuts alike (headerCutsB_sound cuts)

end PathInstances
