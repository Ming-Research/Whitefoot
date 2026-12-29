import Fixtures.EntryReturnChecks
import Fixtures.PinnedActs
import Whitefoot.DescribeProof.ClauseReads.AtHeader
import Whitefoot.SafetyProof.PinnedEdges
import Whitefoot.SafetyProof.StatePath

/-!
# What a loop's header reads of an arrival, checked at one valuation

`enteredB` and `repeatedB` check `LoopEntered` and `LoopRepeated` of a loop that
states no invariant and summarizes no reference. The visits check placement and occupancy.
The formed header's write list determines which contents survive.
-/

namespace PathInstances

open Kernel StateProof ReferentVersions StatementInstances EntryReturnInstances

variable {σ : StateSetting}

/-- Decide the store conditions of two visits with the same places and entry. -/
def unwrittenB (enter : State σ) (h : HeaderInfo) (a b : ArrivalAt σ) : Bool :=
  enter.roots.all fun r => (a.place r.1).all fun p =>
    match enter.formal? r.1 with
    | some d => (a.capture d).any fun ref => (enter.tyOf r.2).any fun ty =>
        decide ((captureContents a.store ref).isSome = (captureContents b.store ref).isSome) ||
          (h.replacesBinding r.1 ||
            (observedEach enter d (a.inputs d) a.entry ty (captureContents b.store ref)).isEmpty)
    | none =>
      sameHeld (a.store.get? p) (b.store.get? p) || (h.replacesBinding r.1 ||
        match a.store.get? p, b.store.get? p with
        | some (.owned _), some (.owned _) => true
        | _, _ => false)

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
    refine ⟨ref, ty, cap, type, ?_⟩
    simpa only [Bool.or_eq_true, decide_eq_true_eq, List.isEmpty_iff] using one
  | none =>
    simp only [formal, Bool.or_eq_true] at one ⊢
    rcases one with same | replaced | filled
    · exact .inl (sameHeld_eq same)
    · exact .inr (.inl replaced)
    right
    right
    split at filled
    · exact ⟨_, _, by assumption, by assumption⟩
    · cases filled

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
    HeaderCuts row (fun _ => False) enter input h nexts a v := by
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
  · intro r d formal listed ty x type content _
    have one := each r d formal listed
    simp only [Bool.and_eq_true] at one
    have held := one.1.2
    rw [type, Option.all_some, content, Option.all_some] at held
    cases x with
    | ref p ks =>
      obtain ⟨w, at_, typed⟩ := any_some held
      exact ⟨w, at_, typed⟩
    | _ => cases held
  · intro r d formal listed _
    have one := each r d formal listed
    simp only [Bool.and_eq_true] at one
    obtain ⟨e, he, ok⟩ := List.any_eq_true.1 one.1.1.1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ⟨e, he, ok.1, ok.2.1⟩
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
    LoopEntered row (fun _ => False) derive enter h nexts a out := by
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
    refine ⟨alike.headerCuts alike (headerCutsB_sound cuts), ?_⟩
    intro u mem
    rw [none_, List.flatMap_nil] at mem
    cases mem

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
    LoopRepeated row (fun _ => False) derive enter input h nexts prev a out := by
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
    refine ⟨(alike.down wfE wf within).headerCuts alike (headerCutsB_sound cuts), ?_⟩
    intro u mem
    rw [none_, List.flatMap_nil] at mem
    cases mem

end PathInstances
