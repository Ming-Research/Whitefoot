module

public import Whitefoot.DescribeProof.Arrivals
public import Whitefoot.DescribeProof.ClauseReads.RootsToward
public import Whitefoot.DescribeProof.Forms.Began
public import Whitefoot.DescribeProof.Forms.Carrying
public import Whitefoot.DescribeProof.Forms.Opening
public import Whitefoot.DescribeProof.Others
public import Whitefoot.DescribeProof.SiteOnward
public import Whitefoot.DescribeProof.SiteTargets
public import Whitefoot.OwnProofs.StackLocal

/-!
# What an arrival after a row reads (part L8, #2026)

The machine at a strand's next arrival gives it by the activation's record:

- `placed_readable`: each root of the state there is placed at one the strand can
  read, as every reference a store holds selects only what its binding's
  activation may read (`StackOrder.targetsAt`);
- `opens_same`, `places_opened`: each opened root is where its binding points,
  and each other root stays where it was at the row;
- `took_there`: the join there took the edge from the row's point;
- `header_slots`, `slots_back`: no hidden slot is listed at a point past a loop's
  header, and at another what the slots hold is what it was.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof.Arrivals

open ReadyArrivalsProof StrandLocal Others StateProof

/-! ## Roots an activation may read -/

/-- What each reference of a store selects is what its binding's activation may
read. -/
def HoldsWithin (t : Store) : Prop :=
  ∀ (act : ActId) (x : String) (v : Held), t.root? (.binding act x) = some v →
    ∀ q ∈ v.places, ExitFacts.accessible .machine act q.root

theorem holds_within_on {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m : Machine P}
    {now : Prop} {K : Machine P → Prop} (order : R.order = .machine) (reach : R.ReachedOver now K m) : HoldsWithin m.store := by
  intro act x v hv q hq
  cases ht : v.targets with
  | none =>
    cases v with
    | owned w => exact absurd hq List.not_mem_nil
    | ref _ _ => cases ht
    | range _ _ _ => cases ht
  | some ts =>
    obtain ⟨selected, support⟩ := StackOrder.targetsAt reach hv ht
    rw [order] at selected support
    rcases List.mem_append.1 (show q ∈ v.targets.getD [] ++ v.support.places from hq) with mem | mem
    · rw [ht] at mem
      exact selected q mem
    · exact support q mem

theorem holds_within {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m : Machine P}
    {now : Prop} {K : Machine P → Prop} (reach : R.run.ReachedOver now K m) : HoldsWithin m.store :=
  holds_within_on (R := R.run) rfl reach

theorem own_accessible (act : ActId) (x : String) : ExitFacts.accessible .machine act (Place.binding act x).root :=
  ⟨rfl, .inl rfl⟩

theorem referred_within {t : Store} (ok : HoldsWithin t) {act : ActId} {x : String} {p : Place}
    (h : referredPlace t act x = some p) : ExitFacts.accessible .machine act p.root := by
  have held : ∀ v, t.get? (Place.binding act x) = some v → ∀ q ∈ v.places, ExitFacts.accessible .machine act q.root :=
    fun v hv q hq => ok act x v hv q hq
  unfold referredPlace at h
  split at h
  · rename_i found
    cases h
    exact held _ found _ (ref_places.mpr (.inl rfl))
  · rename_i found
    cases h
    exact held _ found _ (range_places.mpr (.inr (.inl rfl)))
  · cases h

theorem opened_within {t : Store} (ok : HoldsWithin t) (act : ActId) :
    ∀ (pairs : List (String × String)) (opened : List (String × Place)),
      (∀ e ∈ opened, ExitFacts.accessible .machine act e.2.root) →
        ∀ e ∈ openedAfter t act pairs opened, ExitFacts.accessible .machine act e.2.root
  | [], _, h => h
  | (r, x) :: rest, opened, h => by
    refine opened_within ok act rest
      ((referredPlace t act x).toList.map (r, ·) ++ opened.filter (·.1 != r)) fun e he => ?_
    rcases List.mem_append.mp he with he | he
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
      exact referred_within ok (Option.mem_toList.mp hq)
    · exact h e (List.mem_filter.mp he).1

section Records

variable {P : Type}

/-- What an activation's record gives is what it may read. -/
structure RecordWithin (act : ActId) (r : ArrivalRecord P) : Prop where
  entry : HoldsWithin r.entry
  opened : ∀ e ∈ r.opened, ExitFacts.accessible .machine act e.2.root

/-- Every record of a list gives what its activation may read. -/
def RecordsWithin (w : ArrivalState P) : Prop := ∀ s act r, w.get (s, act) = some r → RecordWithin act r

variable [BEq P] [PointReading P] {joinOf : P → Option String} {preds : P → List P}
  {opens : P → List (String × String)}

theorem step_within {w : ArrivalState P} {m : Machine P} (ok : HoldsWithin m.store) (h : RecordsWithin w)
    (a : StepArrival P) : RecordsWithin (arrivalStep joinOf preds opens w a m) := by
  intro s act r hr
  by_cases same : (s, act) = (a.strand, a.frame.readAct)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    rw [step_get_self] at hr
    cases found : w.get (a.strand, a.frame.readAct) with
    | none =>
      rw [found] at hr
      obtain rfl := Option.some.inj hr
      exact ⟨ok, fun e (h : e ∈ ([] : List (String × Place))) => by cases h⟩
    | some r0 =>
      rw [found] at hr
      obtain rfl := Option.some.inj hr
      have old := h _ _ _ found
      exact ⟨old.entry, opened_within ok _ _ _ old.opened⟩
  · rw [step_get_other w a m same] at hr
    exact h s act r hr

theorem into_within {m : Machine P} (ok : HoldsWithin m.store) :
    ∀ (as : List (StepArrival P)) (w : ArrivalState P), RecordsWithin w →
      RecordsWithin (arrivalsInto joinOf preds opens w as m)
  | [], _, h => h
  | a :: as, w, h => into_within ok as (arrivalStep joinOf preds opens w a m) (step_within ok h a)

theorem records_within : ∀ (prior : List (Machine P)) (m : Machine P), (∀ n ∈ m :: prior, HoldsWithin n.store) →
    ∀ w, recordsAt joinOf preds opens (m :: prior) = some w → RecordsWithin w
  | [], m, ok, w, h => by
    rw [recordsAt_one] at h
    cases h
    exact into_within (ok m List.mem_cons_self) _ _ fun _ _ _ h => by simp [ArrivalState.get] at h
  | m0 :: before, m, ok, w, h => by
    obtain ⟨u, hu⟩ := recordsAt_some (joinOf := joinOf) (preds := preds) (opens := opens) before m0
    rw [recordsAt_cons hu] at h
    cases h
    exact into_within (ok m List.mem_cons_self) _ _
      (records_within before m0 (fun n hn => ok n (List.mem_cons_of_mem _ hn)) u hu)

end Records

theorem places_within {entry : Store} (ok : HoldsWithin entry) {opened : List (String × Place)} {act : ActId}
    (h : ∀ e ∈ opened, ExitFacts.accessible .machine act e.2.root) {referent : String → Option String} {r : String} {p : Place}
    (at_ : placesAt entry opened act referent r = some p) : ExitFacts.accessible .machine act p.root := by
  unfold placesAt at at_
  split at at_
  · split at at_
    · rename_i found
      cases at_
      exact h _ (Opening.mem_of_lookup found)
    · split at at_
      · cases at_
        exact own_accessible _ _
      · exact referred_within ok at_
  · cases at_
    exact own_accessible _ _

section Reading

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}

/-- Every machine of an execution holds references only into what the activation
of each may read. -/
theorem stores_within {w : Witness R} {permits : HostPermits} {m : Machine SourcePt}
    (h : LandsAt w permits src env start received m) {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior)) : ∀ n ∈ m :: prior, HoldsWithin n.store := by
  intro n hn
  obtain ⟨later, earlier, eq⟩ := List.append_of_mem hn
  exact holds_within (R := w.realized src env start received) (h.suffix ex ⟨later, eq.symm⟩).landed.arrived

/-- Each root an arrival places is at one the activation it is read in may
read. -/
theorem placed_within {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ok : ∀ n ∈ m :: prior, HoldsWithin n.store) (s : StrandId) (f : Frame SourcePt) {r : String} {p : Place}
    (at_ : (R.reading src m prior s f).place r = some p) : ExitFacts.accessible .machine f.readAct p.root := by
  obtain ⟨w, hw⟩ := recordsAt_some (joinOf := (R.symbolic src).joinOf) (preds := (R.symbolic src).preds)
    (opens := (R.symbolic src).opens) prior m
  have hw' : R.recordsOf src (m :: prior) = some w := hw
  have all : RecordsWithin w := records_within prior m ok w hw
  unfold Reader.reading arrivalRead recordKey at at_
  dsimp only at at_
  rw [hw', Option.bind_some] at at_
  cases found : w.get (s, f.readAct) with
  | none =>
    simp only [found, Option.map_none, Option.getD_none] at at_
    exact places_within (ok m List.mem_cons_self) (fun _ h => by cases h) at_
  | some rec_ =>
    simp only [found, Option.map_some, Option.getD_some] at at_
    exact places_within (all _ _ _ found).entry (all _ _ _ found).opened at_

/-- Each root of the state at an arrival's point is placed at one the strand can
read, where none is placed at the state of an object the strand does not hold
(`OthersKeep.apart`). -/
theorem placed_readable {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ok : ∀ n ∈ m :: prior, HoldsWithin n.store) {s : StrandId} {f : Frame SourcePt} (own : f.readAct.1 = s)
    {holding : List ObjId} {state : State (R.setting src)}
    (apart : ∀ o, o ∉ holding → storeRootApart state (R.reading src m prior s f) (.state o) = true) :
    ∀ x ∈ state.roots, ∀ p, (R.reading src m prior s f).place x.1 = some p → Readable ActOrder.machine.home s holding p.root := by
  rintro ⟨y, ver⟩ mem p at_
  have near := placed_within ok s f at_
  refine readable_of_accessible (ord := .machine) own p.root near ?_
  cases root : p.root with
  | state o =>
    show o ∈ holding
    refine Classical.byContradiction fun no => ?_
    have all := apart o no
    unfold storeRootApart at all
    have one : ((R.reading src m prior s f).place y).all (·.root != Root.state o) = true :=
      (Bool.and_eq_true_iff.1 (List.all_eq_true.1 all (y, ver) mem)).1
    have here : (p.root != Root.state o) = true := Formed.option_all.1 one p at_
    rw [root] at here
    simp at here
  | _ => exact True.intro

/-- What an arrival reads of its activation's record. -/
theorem reading_record {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    {r : ArrivalRecord SourcePt} (record : recordOf R src (m :: prior) s f.readAct = some r) :
    (R.reading src m prior s f).entry = r.entry ∧
      (R.reading src m prior s f).place = placesAt r.entry r.opened f.readAct referentBinding ∧
      ∀ j, (R.reading src m prior s f).took j = r.took.lookup j := by
  unfold recordOf at record
  unfold Reader.reading arrivalRead recordKey
  dsimp only
  rw [record]
  exact ⟨rfl, rfl, fun _ => rfl⟩

end Reading

/-! ## The places -/

theorem lookup_filter {k r : String} (ne : k ≠ r) : ∀ l : List (String × Place),
    (l.filter (·.1 != r)).lookup k = l.lookup k
  | [] => rfl
  | (a, p) :: l => by
    rw [List.filter_cons]
    split
    · rw [List.lookup_cons, List.lookup_cons, lookup_filter ne l]
    · rename_i drop
      have same : a = r := by simpa using drop
      have away : (k == a) = false := beq_eq_false_iff_ne.2 (same ▸ ne)
      rw [lookup_filter ne l, List.lookup_cons, away]

/-- What the record has after the arrival by which one root opens at `q`. -/
theorem opened_one {store : Store} {act : ActId} {r x : String} {q : Place} (at_ : referredPlace store act x = some q)
    (opened : List (String × Place)) (k : String) :
    (openedAfter store act [(r, x)] opened).lookup k = if k = r then some q else opened.lookup k := by
  show ((referredPlace store act x).toList.map (r, ·) ++ opened.filter (·.1 != r)).lookup k = _
  rw [at_]
  show ((r, q) :: opened.filter (·.1 != r)).lookup k = _
  rw [List.lookup_cons]
  split
  · rename_i same
    rw [ite_eq_left (eq_of_beq same)]
  · rename_i other
    have ne : k ≠ r := beq_eq_false_iff_ne.1 other
    rw [ite_eq_right ne, lookup_filter ne]

section Opened

variable {R : Reader} {src : SourceProgram}

/-- The point and its edge record the same roots, each paired with its binding. -/
theorem opens_same (accepts : R.Accepts src) (reads : R.Reads src) {p : SourcePt} (caller : p.caller = none)
    {st : State (R.setting src)} (state : R.stateAt src (SPt.of p) = some st) {f : SourceFn}
    (hf : f ∈ (R.source src).fns) (named : p.fn = f.name) {s0 : Tree} (stands : stmtAt f.body p.pos = some s0)
    {e : SymEdge (R.setting src)}
    (edge : e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) f p) :
    (R.symbolic src).opens p = e.opens ∧ ∀ r ∈ e.opens, referentBinding r.1 = some r.2 := by
  by_cases first : s0.stmt.prod = "atomic_stmt" ∧ p.phase = 0
  · obtain ⟨kind, phase⟩ := first
    have opens := Opening.opens_at accepts reads caller state hf named stands phase kind
    have eq := (Opening.atomic_opens stands phase kind e edge).1
    refine ⟨opens.trans eq.symm, fun r mem => ?_⟩
    rw [eq] at mem
    obtain ⟨t, _, rfl⟩ := List.mem_map.1 mem
    exact referentBinding_referentName _
  · have away : Formed.prodAt f.body p.pos = some "atomic_stmt" → p.phase ≠ 0 := by
      intro kind phase
      refine first ⟨?_, phase⟩
      unfold Formed.prodAt at kind
      rw [stands] at kind
      exact Option.some.inj kind
    have none_ : e.opens = [] := Opening.opens_closed (Opening.symEdges_shut _ _ _ away e edge)
    rw [none_]
    exact ⟨Opening.opens_away reads hf named away, fun _ mem => absurd mem List.not_mem_nil⟩

/-- Updating the record once per binding preserves earlier updates at other
names. Repeated names agree because each is checked against the same place map. -/
theorem opened_many {store : Store} {act : ActId} {place : String → Option Place}
    {pairs : List (String × String)}
    (bound : ∀ r ∈ pairs, ∃ q, referredPlace store act r.2 = some q ∧ place r.1 = some q)
    (os : List (String × Place)) (y : String) :
    (openedAfter store act pairs os).lookup y = if pairs.any (·.1 == y) then place y else os.lookup y := by
  induction pairs generalizing os with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨q, at_, eq⟩ := bound r List.mem_cons_self
    change (openedAfter store act rs (openedAfter store act [r] os)).lookup y = _
    rw [ih (fun t mem => bound t (List.mem_cons_of_mem _ mem)), opened_one at_, List.any_cons]
    by_cases same : y = r.1
    · subst y
      simp [eq]
    · rw [ite_eq_right same, beq_eq_false_iff_ne.2 (Ne.symm same), Bool.false_or]

/-- At the arrival, each opened root names the place selected by its own
binding. All other roots retain their places. -/
theorem places_opened {m n : Machine SourcePt} {prior later : List (Machine SourcePt)} {s : StrandId}
    {f g : Frame SourcePt} (own : g.readAct = f.readAct) {r r' : ArrivalRecord SourcePt}
    (before : recordOf R src (n :: later) s g.readAct = some r)
    (after : recordOf R src (m :: prior) s f.readAct = some r') (entry : r'.entry = r.entry)
    {opens : List (String × String)} (opened : r'.opened = openedAfter m.store f.readAct opens r.opened)
    {place : String → Option Place} (names : ∀ r ∈ opens, referentBinding r.1 = some r.2)
    (bound : ∀ r ∈ opens, ∃ q, referredPlace m.store f.readAct r.2 = some q ∧ place r.1 = some q) :
    (R.reading src m prior s f).entry = (R.reading src n later s g).entry ∧
      ∀ y, (R.reading src m prior s f).place y =
        if opens.any (·.1 == y) then place y else (R.reading src n later s g).place y := by
  obtain ⟨entry0, place0, _⟩ := reading_record before
  obtain ⟨entry1, place1, _⟩ := reading_record after
  refine ⟨entry1.trans (entry.trans entry0.symm), fun y => ?_⟩
  rw [place1, place0, entry, own, opened]
  have look := opened_many bound r.opened y
  by_cases hit : opens.any (·.1 == y) = true
  · obtain ⟨t, mem, hy⟩ := List.any_eq_true.1 hit
    obtain rfl := eq_of_beq hy
    obtain ⟨q, _, eq⟩ := bound t mem
    simp [placesAt, names t mem, look, hit, eq]
  · simp only [placesAt, look, ite_eq_right hit]


end Opened

/-! ## The join -/

/-- The inputs the joins took at the arrival after a row are those before it, but
that of the join there, which is the row's point. -/
theorem took_there {σ : StateSetting} {c : SrcCode σ} {from_ d : SourcePt} {used : Option (String × Nat)}
    (records : Formed.RecordsInput c from_ d used) {before took : String → Option Nat}
    (there : Formed.TookThere used before took) {r r' : ArrivalRecord SourcePt} (was : ∀ j, before j = r.took.lookup j)
    (eq : r'.took = match c.joinOf d with
      | some j => setTook r.took j ((c.preds d).findIdx? (· == from_))
      | none => r.took) : ∀ j, r'.took.lookup j = took j := by
  intro x
  cases used with
  | none =>
    have join : c.joinOf d = none := records
    have there : took = before := there
    rw [join] at eq
    rw [eq, there]
    exact (was x).symm
  | some u =>
    obtain ⟨j, i⟩ := u
    obtain ⟨join, index⟩ : c.joinOf d = some j ∧ (c.preds d).findIdx? (· == from_) = some i := records
    have there : took = fun x => if x == j then some i else before x := there
    rw [join] at eq
    have eq : r'.took = setTook r.took j ((c.preds d).findIdx? (· == from_)) := eq
    rw [eq, index, SiteSteps.took_lookup, there]
    show _ = if x == j then some i else before x
    rw [was x]

/-! ## The hidden slots -/

section Slots

variable {R : Reader} {src : SourceProgram}

open _root_.Kernel.DescribeProof.Formed SiteTargets FirstReads in
/-- The row at a point an edge past a loop's header leads to lists no hidden
slot. -/
theorem header_slots (reads : R.Reads src) {fn : SourceFn} (hf : fn ∈ (R.source src).fns)
    {e : SymEdge (R.setting src)} (live : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) fn)
    (headed : (Formed.headerOf e.passed).isSome = true) {pt : SourcePt} (dst : e.dst = pt) (act : ActId) :
    hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src) (Code.rowAt (R.code src) pt act) pt act = [] := by
  obtain ⟨good, dfn, plain, _⟩ := live_arrives _ _ _ fn e live
  rw [dst] at good dfn plain
  obtain ⟨q, found⟩ := Option.isSome_iff_exists.1 headed
  have loop : entryLoop fn.body pt.pos pt.phase = some q := good.1.symm.trans found
  have early : pt.phase < 3 := by
    rcases entryLoop_cases loop with ⟨_, _, h⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, _, _, _, h⟩
    · omega
    · have one : emptyBodyPhase = 1 := rfl
      omega
    · omega
  have fresh : ∀ k pi, (R.source src).fn? pt.fn = some k → posInfo k pt.pos = some pi →
      FirstReads.Fresh pt.phase pi := by
    intro k pi there info
    obtain rfl : fn = k := by
      have named := found_fn reads hf
      rw [← dfn] at named
      exact Option.some.inj (named.symm.trans there)
    obtain ⟨s1, at_, eq⟩ := Option.map_eq_some_iff.1 info
    have prod : ∀ {p : String}, prodAt fn.body pt.pos = some p → pi.stmt.prod = p := by
      intro p h
      unfold prodAt at h
      rw [at_] at h
      rw [← eq]
      exact Option.some.inj h
    rcases entryLoop_cases loop with ⟨kind, here, h⟩ | ⟨kind, here, h, _⟩ | ⟨_, _, _, _, _, _, h⟩
    · exact .inr (.inr (.inr (.inr (.inr ⟨.inl h, prod (by rw [here]; exact kind)⟩))))
    · exact .inr (.inr (.inr (.inl ⟨h, prod (by rw [here]; exact kind)⟩)))
    · exact .inl h
  refine SitePlaces.no_slots (.inl (by omega)) ?_
  show FirstReads.Begins _ ((R.code src).rowAt pt act)
  have names : ∀ g ∈ (R.source src).fns, FnNamesOf Unhashed g := fun g hg => reads_unhashed reads hg
  unfold SiteCode.rowAt
  split
  · exact launch_begins names _ _ _
  · rw [plain]
    show Begins _ ((R.code src).plainRow pt act)
    have resume : (pt.phase == loopLaunchPhase) = false := beq_eq_false_iff_ne.2 (by unfold loopLaunchPhase; omega)
    have leave : (pt.phase == runLeavePhase) = false := beq_eq_false_iff_ne.2 (by unfold runLeavePhase; omega)
    unfold SiteCode.plainRow
    split
    · exact fresh_begins names plain fresh _
    · rename_i k found
      split
      · unfold loopHeaderRow
        split
        · exact True.intro
        · rename_i pi info
          exact counter_apart (pt := pt) (names k (List.mem_of_find?_eq_some found)) info act
      · simp only [resume, leave, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact fresh_begins names plain fresh _

/-- The slots agree at an arrival where they agreed at one whose store has what
it has at the activation's bindings, under a valuation each name of a value
stands for the same as. -/
theorem slots_back {σ : StateSetting} {S T : State σ} {u w : SValuation} {a b : ArrivalAt σ} {act : ActId}
    {slots : List (String × String × Option (Nat × Nat))}
    (store : ∀ x, b.store.get? (Place.binding act x) = a.store.get? (Place.binding act x))
    (names : ∀ x h, contentIn (evalAll σ u S) (S.canon x) = some h → contentIn (evalAll σ w T) (T.canon x) = some h)
    (agree : slotsAgree σ S u a act slots = true) : slotsAgree σ T w b act slots = true := by
  unfold slotsAgree at agree ⊢
  dsimp only at agree ⊢
  refine List.all_eq_true.2 ?_
  rintro ⟨slot, x, part⟩ mem
  have one := List.all_eq_true.1 agree _ mem
  dsimp only at one ⊢
  rw [store slot]
  cases held : a.store.get? (Place.binding act slot) with
  | none => rfl
  | some h =>
    rw [held] at one
    have given : slotContent (evalAll σ w T) (T.canon x) part = slotContent (evalAll σ u S) (S.canon x) part := by
      cases value : contentIn (evalAll σ u S) (S.canon x) with
      | some c =>
        have same : contentIn (evalAll σ w T) (T.canon x) = contentIn (evalAll σ u S) (S.canon x) :=
          (names x c value).trans value.symm
        cases part with
        | none => exact same
        | some i =>
          have whole : contentValue (evalAll σ w T) (T.canon x) = contentValue (evalAll σ u S) (S.canon x) := by
            unfold contentValue
            rw [same]
          show (contentValue _ _).bind _ = (contentValue _ _).bind _
          rw [whole]
      | none =>
        exfalso
        have lacks : slotContent (evalAll σ u S) (S.canon x) part = none := by
          cases part with
          | none => exact value
          | some i =>
            have whole : contentValue (evalAll σ u S) (S.canon x) = none := by
              unfold contentValue
              rw [value]
            show (contentValue _ _).bind _ = none
            rw [whole]
            rfl
        replace one : sameHeld (some h) (slotContent (evalAll σ u S) (S.canon x) part) = true := one
        rw [lacks] at one
        cases one
    show sameHeld (some h) (slotContent (evalAll σ w T) (T.canon x) part) = true
    rw [given]
    exact one

end Slots

end DescribeProof.Arrivals
end Kernel
