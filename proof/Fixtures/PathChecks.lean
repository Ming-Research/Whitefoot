import Fixtures.LoopChecks
import Fixtures.SupportChecks

/-!
# An activation's edges, taken at one valuation

A `Stand` is where one execution of an activation stands: its arrival, one
valuation of it, and the last visit of the loop it is in. `stepTo`, `enterTo`,
`repeatTo` and `returnTo` take one edge from there, and `readAt` lets the machine
read another store at the same point. Each checks what its own edge does and
nothing of whether a state covers the arrival. `Reached` says what they keep: a
`StatePath` to the arrival, on which the valuation pins the state's values, and
the recorded run over the same edges, which has at each header what
`StatePath.record` concludes there.

An activation is in one loop at most here, and takes no join.
-/

namespace PathInstances

open Kernel StateProof FollowsProof ReferentVersions DescribeProof DescribeProof.FormalsApart StatementInstances
  EntryReturnInstances

variable {σ : StateSetting}

structure Stand (σ : StateSetting) where
  point : SPt
  arrival : ArrivalAt σ
  value : SValuation
  visit : Option (SPt × ArrivalAt σ) := none

/-- The arrivals of one activation share its entry store, its places and the
joins it took, where it takes none. -/
def SameBase (a b : ArrivalAt σ) : Prop := b.entry = a.entry ∧ b.place = a.place ∧ b.took = a.took

theorem SameBase.trans {a b d : ArrivalAt σ} (h : SameBase a b) (h' : SameBase b d) : SameBase a d :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.trans h.2.2⟩

/-- What a recorded run keeps of an arrival at a header or an invariant, as
`Reader.Seen` says it of a program: a valuation the run admits covers the
arrival and types what the state measures. -/
def Seen (c : SrcCode σ) (derive : State σ → Obligation → Bool) (p : SPt) (a : ArrivalAt σ)
    (inputs : SValuation → Prop) : Prop :=
  ∃ st v, stateAt c derive p = some st ∧ Measured st a inputs v

/-- The end of a path is seen. -/
theorem path_seen {c : SrcCode σ} {derive : State σ → Obligation → Bool} {row : List RowEntry} {id : ActId}
    {alive : String → Prop} {inside : List (Visit σ)} {p : SPt} {a : ArrivalAt σ} {prior : SValuation → Prop}
    (rules : CodeRules c derive) (path : StatePath c derive row id alive inside p a prior) :
    Seen c derive p a prior := by
  obtain ⟨s, v, record⟩ := path.record rules
  exact ⟨s, v, record.lookup, record.measured⟩

structure Reached (c : SrcCode σ) (derive : State σ → Obligation → Bool) (row : List RowEntry) (id : ActId)
    (base : ArrivalAt σ) (z : Stand σ) (inside : List (Visit σ)) (prior : SValuation → Prop) (st : State σ) :
    Prop where
  path : StatePath c derive row id (fun _ => False) inside z.point z.arrival prior
  state : stateAt c derive z.point = some st
  pinned : Pinned st z.arrival prior z.value
  separate : Separate st z.arrival
  shares : SameBase base z.arrival
  unmarked : z.arrival.saved = none
  visit : ∀ q prev, z.visit = some (q, prev) → SameBase base prev ∧ ∃ last e eacts h est,
    SymCode.into c q = .header e eacts h ∧ stateAt c derive e = some est ∧
      (⟨q, prev, last, est.applyAll eacts, h⟩ : Visit σ) ∈ inside
  run : SymRun σ c derive (Seen c derive) z.point z.arrival prior
  runs : ∀ V ∈ inside, SymRun σ c derive (Seen c derive) V.point V.arrival V.last

/-- The activation stands at `z`. -/
def Stands (c : SrcCode σ) (derive : State σ → Obligation → Bool) (row : List RowEntry) (id : ActId)
    (base : ArrivalAt σ) (z : Stand σ) : Prop :=
  ∃ inside prior st, Reached c derive row id base z inside prior st

/-! ## Acts that open no state -/

/-- An act that places no root elsewhere. -/
def rooted : Act σ → Bool
  | .atomic .. => false
  | _ => true

section Checks
variable [DecidableEq σ.Ty]

theorem takeAct_base {history : HistoryOf σ} {later : SValuation} {st : State σ} {v : SValuation} {a b : ArrivalAt σ}
    {act : Act σ} (plain : rooted act = true) (h : takeAct history later st v a act = some b) : SameBase a b := by
  cases act with
  | atomic => cases plain
  | write | declare =>
    simp only [takeAct, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, h⟩ := h
    split at h
    · cases h
      exact ⟨rfl, rfl, rfl⟩
    · cases h
  | through =>
    simp only [takeAct] at h
    split at h
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨_, _, _, _, h⟩ := h
      split at h
      · cases h
        exact ⟨rfl, rfl, rfl⟩
      · cases h
    · cases h
  | readThrough =>
    simp only [takeAct] at h
    split at h
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨_, _, _, _, h⟩ := h
      split at h
      · cases h
        exact ⟨rfl, rfl, rfl⟩
      · cases h
    · cases h
  | refPart | measureThrough =>
    simp only [takeAct] at h
    split at h
    · split at h
      · cases h
        exact ⟨rfl, rfl, rfl⟩
      · cases h
    · cases h
  | constant | entries => simp [takeAct] at h
  | slice =>
    simp only [takeAct, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨_, rfl⟩ := h
    exact ⟨rfl, rfl, rfl⟩
  | _ =>
    simp only [takeAct] at h
    split at h
    · cases h
      exact ⟨rfl, rfl, rfl⟩
    · cases h

theorem pinActs_base {history : HistoryOf σ} {later : SValuation} :
    ∀ {acts : List (Act σ)} {st : State σ} {a b : ArrivalAt σ} {v d : SValuation}, acts.all rooted = true →
      pinActs history later st acts a v = some (b, d) → SameBase a b
  | [], _, _, _, _, _, _, h => by
    cases h
    exact ⟨rfl, rfl, rfl⟩
  | act :: acts, st, a, b, v, d, plain, h => by
    obtain ⟨⟨m, e⟩, one, rest⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨here, later_⟩ := Bool.and_eq_true_iff.1 plain
    refine SameBase.trans ?_ (pinActs_base later_ rest)
    unfold pinAct at one
    dsimp only at one
    split at one
    · obtain ⟨x, took, one⟩ := Option.bind_eq_some_iff.1 one
      split at one
      · cases one
        exact takeAct_base here took
      · cases one
    · cases one

/-! ## The edges -/

/-- `EntryRecords.OutsideRefs`, read off the store. -/
def outsideB (s : Store) (act : ActId) : Bool :=
  s.roots.all fun x =>
    match x.1 with
    | .binding b _ => b != act || (match x.2.targets with
      | some ts => ts.all (outsideAct act) && x.2.support.places.all (outsideAct act)
      | none => true)
    | _ => true

omit [DecidableEq σ.Ty] in
theorem outsideB_sound {s : Store} {act : ActId} (h : outsideB s act = true) : EntryRecords.OutsideRefs s act := by
  intro x v ts root targets
  have one := List.all_eq_true.1 h (.binding act x, v) (StrandLocal.mem_of_root? root)
  simp only [bne_self_eq_false, Bool.false_or, targets, Bool.and_eq_true] at one
  exact one

section Edges
variable {α : Type} (history : HistoryOf σ) (later : SValuation) (c : SrcCode σ)
  (derive : State σ → Obligation → Bool) (body : Body α) (id : ActId)

/-- The acts of an edge from the state `st`, with what their writes need. -/
def actsFrom (st : State σ) (acts : List (Act σ)) (a : ArrivalAt σ) (v : SValuation) :
    Option (ArrivalAt σ × SValuation) :=
  if acts.all rooted && supportB history later body id st acts a v then
    (pinActs history later st acts a v).filter (·.1.saved.isNone)
  else none

/-- The arrival at an activation's entry, in the store `s`. -/
def entryArrival (s : Store) (h : σ.History) : ArrivalAt σ :=
  { store := s, entry := s, history := h, place := placesAt s [] id referentBinding, took := fun _ => none }

/-- The entry of the activation. -/
def entryTo (q : SPt) (s : Store) (h : σ.History) : Option (Stand σ) :=
  match SymCode.into c q with
  | .entry sig =>
    (stateAt c derive q).bind fun t =>
      if entryB sig (entryArrival id s h) && (outsideB s id &&
          ((sig.params.all fun p => (referentBinding p.1).isNone) &&
            State.settled t {} (entryArrival id s h) (placed later (entryArrival id s h)) (fun _ => false) [])) then
        some ⟨q, entryArrival id s h, placed later (entryArrival id s h), none⟩ else none
  | _ => none

/-- An edge between two points of a block. -/
def stepTo (z : Stand σ) (q : SPt) : Option (Stand σ) :=
  match SymCode.into c q with
  | .step p acts =>
    if p = z.point then
      (stateAt c derive p).bind fun st => (stateAt c derive q).bind fun t =>
        (actsFrom history later body id st acts z.arrival z.value).bind fun x =>
          if State.settled t (st.applyAll acts) x.1 x.2 (fun _ => false) [] then some ⟨q, x.1, x.2, z.visit⟩ else none
    else none
  | _ => none

/-- Whether the valuation at a header pins the state there. -/
def headerPinned (t enter : State σ) (h : HeaderInfo) (a : ArrivalAt σ) (v : SValuation) : Bool :=
  (enter.nodes.all fun n => !HeaderInfo.renames h enter a n.name) &&
    State.settled t enter a (HeaderInfo.pinnedAt h enter a v) (fun x => ((h.rootValues enter a).lookup x).isSome) []

/-- The edge that enters a loop. -/
def enterTo (z : Stand σ) (q : SPt) : Option (Stand σ) :=
  match SymCode.into c q with
  | .header p acts h =>
    if p = z.point then
      (stateAt c derive p).bind fun st => (stateAt c derive q).bind fun t =>
        (actsFrom history later body id st acts z.arrival z.value).bind fun x =>
          if enteredB body.row (st.applyAll acts) h x.1 x.2 && headerPinned t (st.applyAll acts) h x.1 x.2 then
            some ⟨q, x.1, HeaderInfo.pinnedAt h (st.applyAll acts) x.1 x.2, some (q, x.1)⟩ else none
    else none
  | _ => none

/-- The edge that ends an iteration, back to the loop's header. -/
def repeatTo (z : Stand σ) (q : SPt) : Option (Stand σ) :=
  match SymCode.into c q, z.visit with
  | .header e eacts h, some (last, prev) =>
    if last = q then
      ((SymCode.nextInputs c q).find? fun x => decide (x.1 = z.point)).bind fun input =>
      (stateAt c derive z.point).bind fun st => (stateAt c derive e).bind fun est => (stateAt c derive q).bind fun t =>
        (actsFrom history later body id st input.2 z.arrival z.value).bind fun x =>
          if repeatedB body.row (est.applyAll eacts) (st.applyAll input.2) h prev x.1 x.2 &&
              headerPinned t (est.applyAll eacts) h x.1 x.2 then
            some ⟨q, x.1, HeaderInfo.pinnedAt h (est.applyAll eacts) x.1 x.2, some (q, x.1)⟩ else none
    else none
  | _, _ => none

/-- The arguments a call passes, as the callee's parameters hold them. -/
def paramsOf (st : State σ) (info : CallInfo σ) (v : SValuation) : List (RootEntry σ.toRelSetting) :=
  info.ctx.params.filterMap fun (x, ty) =>
    ((info.values.lookup x).orElse fun _ => info.refs.lookup x).bind fun y =>
      (contentIn (evalAll σ v st) (st.canon y)).map fun h =>
        { name := x, root := .binding ([], 0) x, held := h, ty := ty }

/-- What the store holds of each root a call wrote. -/
def writtenInputs (st : State σ) (info : CallInfo σ) (a : ArrivalAt σ) : List (String × Option Held) :=
  (callWritten σ st info).nodes.filterMap fun n =>
    if st.has n.name then none else
      match n.kind with
      | .ver (.region _ _ src _) => some (n.name, rootContent st a src.root)
      | _ => none

/-- The return of a call that states no postcondition, which gave the value `w`
and left the store `s`. The caller has no parameter. -/
def returnTo (z : Stand σ) (q : SPt) (s : Store) (w : Owned) : Option (Stand σ) :=
  match SymCode.into c q with
  | .continuation p before info after =>
    if p = z.point then
      (stateAt c derive p).bind fun st => (stateAt c derive q).bind fun t =>
        (actsFrom history later body id st before z.arrival z.value).bind fun x =>
        let mid := st.applyAll before
        (takenFrom s (writtenPlaces mid info x.2 x.1.store) x.1.store).bind fun left =>
          let back : ArrivalAt σ := { x.1 with store := left }
          let result : RootEntry σ.toRelSetting :=
            { name := info.contract.result, root := .binding ([], 0) info.contract.result, held := .owned w,
              ty := info.resultTy }
          let params := paramsOf mid info x.2
          let v := placed ((renewed mid x.2 later).supply
            (writtenInputs mid info back ++ [(info.result, some result.held)])) back
          let cont := callContinuation σ mid info
          if mid.known.isEmpty && (info.contract.ensures.isEmpty && (info.carriedPosts.isEmpty &&
              (σ.typed w info.resultTy && (returnedB mid info x.2 x.1 back params result &&
                (argsB mid info x.2 params && (inputsB mid info back v && (keepsB mid x.2 v &&
                  (sameHeld (contentIn (evalAll σ v cont) info.result) (some result.held) &&
                    (State.settled cont mid back v (CallInfo.regionNew info mid) [info.result] &&
                      (after.all rooted && laterB back body id cont after)))))))))) then
            ((pinActs history later cont after back v).filter (·.1.saved.isNone)).bind fun y =>
              if State.settled t (cont.applyAll after) y.1 y.2 (fun _ => false) [] then some ⟨q, y.1, y.2, none⟩
              else none
          else none
    else none
  | _ => none

/-- The machine reads another store and history at the point. -/
def readsTo (z : Stand σ) (s : Store) (h : σ.History) : Option (Stand σ) :=
  (stateAt c derive z.point).bind fun st =>
    if othersB st z.value z.arrival { z.arrival with store := s, history := h } then
      some { z with arrival := { z.arrival with store := s, history := h } }
    else none

end Edges
end Checks

/-! ## What they give -/

section Sound
variable {α : Type} {history : HistoryOf σ} {later : SValuation} {c : SrcCode σ}
  {derive : State σ → Obligation → Bool} {body : Body α} {id : ActId} {base : ArrivalAt σ} {z y : Stand σ} {q : SPt}

/-- What a state keeps of the loops a path to it is inside. -/
theorem inside_nodes {row : List RowEntry} {inside : List (Visit σ)} {p : SPt} {a : ArrivalAt σ}
    {prior : SValuation → Prop} {st : State σ} (rules : CodeRules c derive)
    (path : StatePath c derive row id (fun _ => False) inside p a prior) (state : stateAt c derive p = some st) :
    ∀ V ∈ inside, (∀ n ∈ V.enter.nodes, n ∈ st.nodes) ∧ V.enter.WellFormed = true := by
  obtain ⟨s, _, record⟩ := path.record rules
  obtain rfl := Option.some.inj (state.symm.trans record.lookup)
  exact fun V mem => ⟨(record.visits V mem).1, (record.visits V mem).2.1⟩

theorem some_covers {row : List RowEntry} {inside : List (Visit σ)} {p : SPt} {a : ArrivalAt σ}
    {prior : SValuation → Prop} {st : State σ} (rules : CodeRules c derive)
    (path : StatePath c derive row id (fun _ => False) inside p a prior) (state : stateAt c derive p = some st) :
    ∃ v, prior v ∧ CoversUnder σ st a v := by
  obtain ⟨s, v, lookup, given, cover, _⟩ := path.covered rules
  obtain rfl := Option.some.inj (state.symm.trans lookup)
  exact ⟨v, given, cover⟩

/-- A return carries a run on. -/
theorem run_returned {good : SPt → ArrivalAt σ → (SValuation → Prop) → Prop} {p : SPt} {a a1 a2 b : ArrivalAt σ}
    {prior args out : SValuation → Prop} (run : SymRun σ c derive good p a prior)
    (back : SymReturn c derive p a prior a1 args a2 q b out) : SymRun σ c derive good q b out := by
  exact .continuation q p a a1 a2 b prior args out run back

/-- The state at a point is the one its rule makes, with its measures read. -/
theorem made_here {t : State σ} (raw : State σ) (rules : CodeRules c derive) (atQ : stateAt c derive q = some t)
    (made : transferRule σ derive (stateAt c derive) (SymCode.into c q) = some raw) : raw.readMeasures = t := by
  have eq := FormsProof.state_made rules.formed.1 atQ
  rw [transfer, made, Option.map_some] at eq
  exact Option.some.inj eq

variable [DecidableEq σ.Ty]

theorem actsFrom_sound (constants : ∀ x, σ.constant x = none) (laws : StateLaws σ) {st : State σ}
    {acts : List (Act σ)} {a b : ArrivalAt σ} {v d : SValuation} {prior : SValuation → Prop}
    (wf : st.WellFormed = true) (formed : st.actsFormed acts = true) (pinned : Pinned st a prior v)
    (separate : Separate st a) (h : actsFrom history later body id st acts a v = some (b, d)) :
    b.saved = none ∧ SameBase a b ∧ ActsSupport body.row id st acts a prior ∧
      ∃ out, ActsTaken σ st acts a b prior out ∧ Pinned (st.applyAll acts) b out d := by
  unfold actsFrom at h
  split at h
  · rename_i ok
    obtain ⟨plain, support⟩ := Bool.and_eq_true_iff.1 ok
    obtain ⟨h, unmarked⟩ := Option.filter_eq_some_iff.1 h
    exact ⟨Option.isNone_iff_eq_none.1 unmarked, pinActs_base plain h, supportB_sound constants laws wf formed pinned separate support,
      pinActs_sound constants laws wf formed pinned h⟩
  · cases h

omit [DecidableEq σ.Ty] in
/-- A header's edge, entering or not, gives a stand there from its path. -/
private theorem header_stands (rules : CodeRules c derive) {t enter input : State σ} {h : HeaderInfo}
    {a : ArrivalAt σ} {v : SValuation}
    {out : SValuation → Prop} {e : SPt} {eacts : List (Act σ)} {est : State σ}
    (path : StatePath c derive body.row id (fun _ => False) [⟨q, a, FromHeader enter input h a out, enter, h⟩] q a
      (FromHeader enter input h a out))
    (run : SymRun σ c derive (Seen c derive) q a (FromHeader enter input h a out)) (atQ : stateAt c derive q = some t)
    (into : SymCode.into c q = .header e eacts h) (atE : stateAt c derive e = some est)
    (from_ : enter = est.applyAll eacts) (wfIn : input.WellFormed = true)
    (within : ∀ n ∈ enter.nodes, n ∈ input.nodes) (pinned : Pinned input a out v) (apart : Separate t a)
    (same : SameBase base a) (unmarked : a.saved = none) (ok : headerPinned t enter h a v = true) :
    Stands c derive body.row id base ⟨q, a, HeaderInfo.pinnedAt h enter a v, some (q, a)⟩ := by
  obtain ⟨sub, wf⟩ := inside_nodes rules path atQ _ List.mem_cons_self
  obtain ⟨fresh, settled⟩ := Bool.and_eq_true_iff.1 ok
  refine ⟨_, _, t, path, atQ, ?_, apart, same, unmarked, fun q' prev eq => ?_, run, fun V mem => ?_⟩
  · exact Pinned.header rules.laws wf wfIn within pinned (rules.wellFormed _ _ atQ) sub fresh settled
  · cases eq
    subst from_
    exact ⟨same, _, e, eacts, h, est, into, atE, List.mem_cons_self⟩
  · obtain rfl := List.mem_singleton.1 mem
    exact run

theorem actsFrom_rows {st : State σ} {acts : List (Act σ)} {a b : ArrivalAt σ} {v d : SValuation}
    (h : actsFrom history later body id st acts a v = some (b, d)) : rowsApartHeld a.entry body id = true := by
  unfold actsFrom at h
  split at h
  · rename_i ok
    exact support_rows (Bool.and_eq_true_iff.1 ok).2
  · cases h

variable (constants : ∀ x, σ.constant x = none) (rules : CodeRules c derive)
  (own : ∀ q p acts h, SymCode.into c q = .header p acts h → HeaderCounters.OwnCounter h)
include constants rules

omit [DecidableEq σ.Ty] in
theorem readsTo_sound {s : Store} {h : σ.History} (at_ : Stands c derive body.row id base z)
    (ok : readsTo c derive z s h = some y) : Stands c derive body.row id base y := by
  obtain ⟨inside, prior, st, r⟩ := at_
  obtain ⟨st', atP, ok⟩ := Option.bind_eq_some_iff.1 ok
  obtain rfl := Option.some.inj (r.state.symm.trans atP)
  split at ok
  case isFalse => cases ok
  case isTrue same =>
    cases ok
    obtain ⟨path, pinned, separate, away⟩ :=
      othersB_sound (b := { z.arrival with store := s, history := h }) constants rules r.path r.state r.pinned
        r.separate rfl rfl rfl same
    exact ⟨inside, prior, st, path, r.state, pinned, separate, r.shares, r.unmarked, r.visit,
      .others z.point z.arrival _ prior r.run rfl rfl rfl away, r.runs⟩

omit [DecidableEq σ.Ty] in
theorem entryTo_sound {s : Store} {h : σ.History} (ok : entryTo later c derive id q s h = some y) :
    Stands c derive body.row id (entryArrival id s h) y := by
  unfold entryTo at ok
  split at ok
  case h_2 => cases ok
  case h_1 sig into =>
    obtain ⟨t, atQ, ok⟩ := Option.bind_eq_some_iff.1 ok
    split at ok
    case isFalse => cases ok
    case isTrue checks =>
      cases ok
      simp only [Bool.and_eq_true] at checks
      obtain ⟨entry, outside, names, settled⟩ := checks
      have arrival := entryB_sound constants entry
      have formed : sig.formed = true := by
        have formed := rules.intoFormed atQ
        rw [into] at formed
        exact formed
      have wf := (transfersExtend σ derive rules.laws).1 sig formed
      have eq := made_here (stateAtEntry σ sig) rules atQ (by rw [into, transferRule])
      have wfT := rules.wellFormed _ _ atQ
      subst eq
      refine ⟨[], _, _, .entry q sig _ _ into atQ arrival, atQ, Pinned.entry rules.laws rfl wfT rfl rfl settled, ?_,
        ⟨rfl, rfl, rfl⟩, rfl, (fun _ _ no => by cases no), .entry q sig _ into arrival,
        fun _ no => absurd no List.not_mem_nil⟩
      exact (entry_separate arrival rfl (outsideB_sound outside) fun p mem =>
        Option.isNone_iff_eq_none.1 (List.all_eq_true.1 names p mem)).along
          ((entry_from rules.laws formed).trans (RootsMade.measures_from rules.laws wf)) rfl

include own

theorem stepTo_sound (at_ : Stands c derive body.row id base z)
    (ok : stepTo history later c derive body id z q = some y) : Stands c derive body.row id base y := by
  obtain ⟨inside, prior, st, r⟩ := at_
  unfold stepTo at ok
  split at ok
  case h_2 => cases ok
  case h_1 p acts into =>
    split at ok
    case isFalse => cases ok
    case isTrue here =>
      subst here
      obtain ⟨st', atP, ok⟩ := Option.bind_eq_some_iff.1 ok
      obtain rfl := Option.some.inj (r.state.symm.trans atP)
      obtain ⟨t, atQ, ok⟩ := Option.bind_eq_some_iff.1 ok
      obtain ⟨⟨b, d⟩, run, ok⟩ := Option.bind_eq_some_iff.1 ok
      split at ok
      case isFalse => cases ok
      case isTrue settled =>
        cases ok
        have wf := rules.wellFormed _ _ atP
        have formed := rules.intoFormed atQ
        rw [into] at formed
        simp only [Into.formedIn, atP, Option.map_some, Option.getD_some] at formed
        obtain ⟨unmarked, same, support, out, taken, next⟩ :=
          actsFrom_sound constants rules.laws wf formed r.pinned r.separate run
        obtain ⟨grown, wf'⟩ := Identities.acts_ok rules.laws acts st wf formed
        have eq := made_here (st.applyAll acts) rules atQ (by rw [into, transferRule, atP, Option.map_some])
        subst eq
        have more := Extend.readMeasures_more rules.laws (Extend.wellFormed_iff.1 wf')
        have stay : StaysInside inside inside (st.applyAll acts).readMeasures := fun V mem =>
          ⟨mem, fun n hn => more.quiet.adds.nodes n (grown n ((inside_nodes rules r.path r.state V mem).1 n hn))⟩
        have path := StatePath.acts inside inside z.point q z.arrival b b prior out out acts st _ r.path atP atQ taken
          support (.inl ⟨into, rfl, rfl⟩) stay
        have apart := (step_apart rules.laws rules.formed rules.wellFormed own
          (SymStep.step z.point q acts st z.arrival b prior out into atP taken) atQ (some_covers rules path atQ)).2
          fun s at' => Option.some.inj (atP.symm.trans at') ▸ r.separate
        exact ⟨inside, out, _, path, atQ, Pinned.close rules.laws wf' next settled, apart, r.shares.trans same, unmarked, r.visit,
          .step z.point q acts st z.arrival b prior out into atP r.run taken, r.runs⟩

theorem enterTo_sound (at_ : Stands c derive body.row id base z)
    (ok : enterTo history later c derive body id z q = some y) : Stands c derive body.row id base y := by
  obtain ⟨inside, prior, st, r⟩ := at_
  unfold enterTo at ok
  split at ok
  case h_2 => cases ok
  case h_1 p acts h into =>
    split at ok
    case isFalse => cases ok
    case isTrue here =>
      subst here
      obtain ⟨st', atP, ok⟩ := Option.bind_eq_some_iff.1 ok
      obtain rfl := Option.some.inj (r.state.symm.trans atP)
      obtain ⟨t, atQ, ok⟩ := Option.bind_eq_some_iff.1 ok
      obtain ⟨⟨b, d⟩, run, ok⟩ := Option.bind_eq_some_iff.1 ok
      split at ok
      case isFalse => cases ok
      case isTrue checks =>
        cases ok
        obtain ⟨entered, pins⟩ := Bool.and_eq_true_iff.1 checks
        have wf := rules.wellFormed _ _ atP
        have formed := rules.intoFormed atQ
        rw [into] at formed
        simp only [Into.formedIn, atP, Option.map_some, Option.getD_some, Bool.and_eq_true] at formed
        obtain ⟨unmarked, same, support, out, taken, next⟩ :=
          actsFrom_sound constants rules.laws wf formed.1.1.1 r.pinned r.separate run
        have wf' := (Identities.acts_ok rules.laws acts st wf formed.1.1.1).2
        have fact : LoopEntered body.row (fun _ => False) derive (st.applyAll acts) h (headerInputs c derive q) b out :=
          enteredB_sound wf' next entered
        have path := StatePath.enters inside [] z.point q z.arrival b prior out acts st t h r.path atP atQ taken support
          into fact fun _ no => absurd no List.not_mem_nil
        have run_ := SymRun.headerEnter (good := Seen c derive) q z.point acts h st z.arrival b prior out into atP r.run
          taken fact.binder fact.summary formed.1.2 fact.available fact.ends fact.batch fact.sources
          (path_seen rules path)
        have apart := (step_apart rules.laws rules.formed rules.wellFormed own
          (SymStep.headerEnter q z.point acts h st z.arrival b prior out into atP taken unmarked) atQ
          (some_covers rules path atQ)).2 fun s at' => Option.some.inj (atP.symm.trans at') ▸ r.separate
        exact header_stands rules path run_ atQ into atP rfl wf' (fun _ hn => hn) next apart
          (r.shares.trans same) unmarked pins

theorem repeatTo_sound (at_ : Stands c derive body.row id base z)
    (ok : repeatTo history later c derive body id z q = some y) : Stands c derive body.row id base y := by
  obtain ⟨inside, prior, st, r⟩ := at_
  unfold repeatTo at ok
  split at ok
  case h_2 => cases ok
  case h_1 e eacts h last prev into visit =>
    split at ok
    case isFalse => cases ok
    case isTrue here =>
      subst here
      obtain ⟨⟨p, acts⟩, found, ok⟩ := Option.bind_eq_some_iff.1 ok
      obtain ⟨st', atP, ok⟩ := Option.bind_eq_some_iff.1 ok
      obtain rfl := Option.some.inj (r.state.symm.trans atP)
      obtain ⟨est, atE, ok⟩ := Option.bind_eq_some_iff.1 ok
      obtain ⟨t, atQ, ok⟩ := Option.bind_eq_some_iff.1 ok
      obtain ⟨⟨b, d⟩, run, ok⟩ := Option.bind_eq_some_iff.1 ok
      split at ok
      case isFalse => cases ok
      case isTrue checks =>
        cases ok
        obtain ⟨repeated, pins⟩ := Bool.and_eq_true_iff.1 checks
        have next := List.mem_of_find?_eq_some found
        have point : p = z.point := by
          have one := List.find?_some found
          exact of_decide_eq_true one
        subst point
        obtain ⟨before, valuations, e', eacts', h', est', into', atE', old⟩ := r.visit _ _ visit
        rw [into] at into'
        cases into'
        obtain rfl := Option.some.inj (atE.symm.trans atE')
        have wf := rules.wellFormed _ _ atP
        have formed := (FormsProof.formed_into rules.formed atQ).1 z.point acts next st atP
        obtain ⟨unmarked, same, support, out, taken, after⟩ :=
          actsFrom_sound constants rules.laws wf formed r.pinned r.separate run
        obtain ⟨grown, wf'⟩ := Identities.acts_ok rules.laws acts st wf formed
        obtain ⟨sub, wfE⟩ := inside_nodes rules r.path r.state _ old
        have within : ∀ n ∈ (est.applyAll eacts).nodes, n ∈ (st.applyAll acts).nodes := fun n hn => grown n (sub n hn)
        have whole := r.shares.trans same
        have fact := fun nexts => repeatedB_sound (derive := derive) (nexts := nexts) constants wfE wf' within after
          (whole.2.1.trans before.2.1.symm) (whole.1.trans before.1.symm)
          (whole.2.2.trans before.2.2.symm) repeated
        have path := StatePath.repeats inside [] z.point _ e z.arrival b prev prior out valuations acts eacts st t est h
          r.path old atP atQ atE taken support into next (fact _)
          (fun _ no => absurd no List.not_mem_nil) fun _ no => absurd no List.not_mem_nil
        have apart := (step_apart rules.laws rules.formed rules.wellFormed own
          (SymStep.headerNext _ z.point e acts eacts h st est z.arrival b prior out into next atE atP taken unmarked) atQ
          (some_covers rules path atQ)).2 fun s at' => Option.some.inj (atP.symm.trans at') ▸ r.separate
        -- The valuation the record has of the last visit stands for every one admitted here,
        -- since the edge pins the values the loop was entered with.
        have back : ∀ u, out u → CoversUnder σ (st.applyAll acts) b u → ∃ w, valuations w ∧
            CoversUnder σ (header σ derive (est.applyAll eacts) h) prev w ∧ KeepsInputs (est.applyAll eacts) w u := by
          intro u given cover
          obtain ⟨s, v, record⟩ := r.path.record rules
          obtain rfl := Option.some.inj (atP.symm.trans record.lookup)
          obtain ⟨v', moved, trace, _⟩ :=
            record.measured.afterActs rules.laws rules.cells taken formed (rules.next _ (z.point, acts) next)
          obtain ⟨_, _, w, _, _, raw, _, same_⟩ := record.visits _ old
          have here : KeepsInputs (st.applyAll acts) v' u := fun n hn =>
            (after.every v' moved.input moved.covered n hn).symm.trans (after.every u given cover n hn)
          exact ⟨w, raw.raw.input, raw.raw.covered, Identities.keeps_trans same_ (Identities.keeps_trans
            (Identities.keeps_down wfE wf sub (trace.keeps rules.laws wf formed))
            (Identities.keeps_down wfE wf' within here))⟩
        have run_ := SymRun.headerNext (good := Seen c derive) _ z.point e acts eacts h st est prev z.arrival b valuations
          prior out into next atE atP (r.runs _ old) r.run taken (fact []).unchanged (fact []).binder (fact []).next
          (fact []).took (fact []).available (fun u given cover => ⟨(fact []).summary u given cover, back u given cover⟩)
          (fact []).batch (fact []).sources
          (path_seen rules path)
        exact header_stands rules path run_ atQ into atE rfl wf' within after apart whole unmarked pins

omit own in
theorem returnTo_sound {s : Store} {w : Owned} (at_ : Stands c derive body.row id base z)
    (ok : returnTo history later c derive body id z q s w = some y) : Stands c derive body.row id base y := by
  obtain ⟨inside, prior, st, r⟩ := at_
  unfold returnTo at ok
  split at ok
  case h_2 => cases ok
  case h_1 p before info after into =>
    split at ok
    case isFalse => cases ok
    case isTrue here =>
      subst here
      obtain ⟨st', atP, ok⟩ := Option.bind_eq_some_iff.1 ok
      obtain rfl := Option.some.inj (r.state.symm.trans atP)
      obtain ⟨t, atQ, ok⟩ := Option.bind_eq_some_iff.1 ok
      obtain ⟨⟨a1, v1⟩, run, ok⟩ := Option.bind_eq_some_iff.1 ok
      obtain ⟨left, writes, ok⟩ := Option.bind_eq_some_iff.1 ok
      dsimp only at ok writes
      split at ok
      case isFalse => cases ok
      case isTrue checks =>
        obtain ⟨⟨b, d⟩, rest, ok⟩ := Option.bind_eq_some_iff.1 ok
        obtain ⟨rest, clean⟩ := Option.filter_eq_some_iff.1 rest
        have unmarked : b.saved = none := Option.isNone_iff_eq_none.1 clean
        split at ok
        case isFalse => cases ok
        case isTrue settled =>
          cases ok
          simp only [Bool.and_eq_true] at checks
          obtain ⟨known, posts, carried, typed, back, passed, inputs, keeps, content, made, plain, own⟩ := checks
          have wf := rules.wellFormed _ _ atP
          have formed := rules.intoFormed atQ
          rw [into] at formed
          simp only [Into.formedIn, atP, Option.map_some, Option.getD_some, Bool.and_eq_true] at formed
          obtain ⟨⟨formedBefore, formedCall⟩, formedAfter⟩ := formed
          obtain ⟨_, same, support, args, taken, arg⟩ :=
            actsFrom_sound constants rules.laws wf formedBefore r.pinned r.separate run
          have wfMid := (Identities.acts_ok rules.laws before st wf formedBefore).2
          have wfCont := ((transfersExtend σ derive rules.laws).2.2.2.2.1 (st.applyAll before) info wfMid formedCall).2
          have returned := Pinned.returned rules.laws wfMid formedCall arg rfl rfl (keepsB_sound keeps)
            (inputsB_sound inputs) (sameHeld_eq content) made
          obtain ⟨out, last, next⟩ := pinActs_sound constants rules.laws wfCont formedAfter returned rest
          have call := returnedB_sound constants writes back
          have given := argsB_sound passed
          have symbolic := SymReturn.mk (c := c) (derives := derive) q z.point before after info st z.arrival a1
            { a1 with store := left } b prior args out _ _ a1.history into atP taken (fun u hu cover =>
              have alike := arg.alike wfMid hu cover
              ⟨alike.returned call, alike.arguments given⟩) ⟨rfl, rfl, w, rfl, typed⟩
            (by
              intro e mem
              rw [List.isEmpty_iff.1 posts] at mem
              cases mem)
            (by
              intro e mem
              rw [List.isEmpty_iff.1 carried] at mem
              cases mem) last (fun _ _ => rfl)
          have none_ : ∀ x, (st.applyAll before).formal? x = none := fun x => by
            cases found : (st.applyAll before).formal? x with
            | none => rfl
            | some d =>
              have mem := formal_known found
              rw [List.isEmpty_iff.1 known] at mem
              cases mem
          have some_ := (FormsProof.acts_covered rules.laws taken wf formedBefore
            (some_covers rules r.path r.state)).2
          have apartMid := (acts_apart rules.laws taken wf formedBefore (some_.imp fun _ h => h.1)).2 r.separate
          have apartCont := apartMid.along (RootsMade.call_from rules.laws wfMid formedCall)
            (b := { a1 with store := left }) rfl
          have path := StatePath.returned inside [] z.point q z.arrival a1 _ b prior args out st t r.path atP atQ
            symbolic
            (fun before' info' after' into' => by
              rw [into] at into'
              cases into'
              refine ⟨support, fun u _ _ _ _ _ _ =>
                ⟨no_formal_cuts none_, later_support rules.laws wfCont formedAfter apartCont ?_ own⟩⟩
              show rowsApartHeld a1.entry body id = true
              rw [show a1.entry = z.arrival.entry from same.1]
              exact actsFrom_rows run)
            fun _ no => absurd no List.not_mem_nil
          have apart := (return_apart rules.laws rules.formed rules.wellFormed symbolic atQ
            ((some_covers rules path atQ).imp fun _ h => h.1)).2
            fun s at' => Option.some.inj (atP.symm.trans at') ▸ r.separate
          have eq := made_here ((callContinuation σ (st.applyAll before) info).applyAll after) rules atQ
            (by rw [into, transferRule, atP, Option.map_some])
          subst eq
          have wfLast := (Identities.acts_ok rules.laws after _ wfCont formedAfter).2
          have onward : SameBase a1 b := pinActs_base (a := { a1 with store := left }) plain rest
          exact ⟨[], out, _, path, atQ, Pinned.close rules.laws wfLast next settled, apart,
            (r.shares.trans same).trans onward, unmarked, (fun _ _ no => by cases no), run_returned r.run symbolic,
            fun _ no => absurd no List.not_mem_nil⟩

end Sound

end PathInstances
