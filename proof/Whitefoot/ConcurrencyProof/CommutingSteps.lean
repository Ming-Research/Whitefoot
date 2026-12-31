module

public import Whitefoot.ConcurrencyProof.DeterminismSteps
public import Whitefoot.ConcurrencyProof.DrainedSquare
public import Whitefoot.ConcurrencyProof.FrameRepeated
public import Whitefoot.ConcurrencyProof.ObjectBirths
public import Whitefoot.ConcurrencyProof.StepsPass
public import Whitefoot.ConcurrencyProof.TakenTurns

/-!
# Two steps the inputs allow can be taken in either order (#779)

`stepsCommute` proves `StepsCommute`. Of two steps the inputs allow at one
machine, by strands kept apart, one can be taken second without a guard being
tested after a write or a shared effect being met twice: not the point of an
atomic statement where the other is none, not the host's production, and else
the one of two strands' steps that has the shared effects (`exchange`). There
`StepsPass.lean` says that neither step depends on the other, so both are taken
after each other as they were (`DrainedSquare.square`), to machines alike but
for the ends of life owed of objects both use. No such end is owed: the inputs
order the ends of one object's handles, so only one of the two steps ends a
handle of it, and the object has a handle after both. Each step takes places of
the inputs' orders the other does not, so it is in its turn after the other
too (`turned`), within the orders (`covered`).

The steps are first taken in the execution the host does not terminate, with
every order open, where `Good` says that no strand is stuck and nothing races.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel.CommutingSteps

open DrainedSquare RecountSide StepSquare StepCounts StepsPass
open TakenTurns (taken order taken_covered takes exclusive turnKept reaches_unterminated stepAt_unterminated)

variable {C P : Type} [Code C P] {c : C} {env : Env} {m n p q w y : Machine P} {a b f g : StepSource}
  {s : StrandId} {z : Effect}

/-! ## The sources of two steps -/

/-- A strand the host produces for waits for its host call. -/
theorem hostMode (host : stepAt c env m (.host s) = some p) :
    ∃ st k dest ws next, m.strand? s = some st ∧ st.mode = .host k dest ws next none := by
  simp only [stepAt] at host
  split at host
  · unfold produceStep at host
    split at host <;> try contradiction
    rename_i st look
    split at host <;> try contradiction
    rename_i k dest ws next mode
    exact ⟨st, k, dest, ws, next, look, mode⟩
  · cases host

/-- A strand the host produces for has no step. -/
theorem hostWaits (reach : Reaches c env (Machine.start c) m) (host : stepAt c env m (.host s) = some p)
    (own : stepAt c env m (.strand s) = some q) : False := by
  obtain ⟨st, k, dest, ws, next, look, mode⟩ := hostMode host
  have owes : st.pending = [] := Classical.byContradiction fun h => by
    have := StepKeeps.owesRuns reach look h
    rw [mode] at this
    cases this
  obtain ⟨b, es, raw⟩ := stepBy_next (own : stepBy c env m s = some q)
  obtain ⟨hend, ⟨x', look', active⟩, room⟩ := stepStrand_next_shape raw
  obtain rfl := Option.some.inj (look.symm.trans look')
  simp only [stepStrand, hend, look, active, room, owes, mode, Bool.false_eq_true, ↓reduceIte] at raw
  cases raw

/-- Two sources that both step concern different strands. -/
theorem concerned (reach : Reaches c env (Machine.start c) m) (ha : stepAt c env m a = some p)
    (hb : stepAt c env m b = some q) (liveA : a ≠ .terminate) (liveB : b ≠ .terminate) (ne : a ≠ b) :
    a.concerns ≠ b.concerns := by
  intro same
  cases a with
  | terminate => exact liveA rfl
  | strand s =>
    cases b with
    | terminate => exact liveB rfl
    | strand t => exact ne (congrArg StepSource.strand same)
    | host t =>
      have same : s = t := same
      subst same
      exact hostWaits reach hb ha
  | host s =>
    cases b with
    | terminate => exact liveB rfl
    | host t => exact ne (congrArg StepSource.host same)
    | strand t =>
      have same : s = t := same
      subst same
      exact hostWaits reach ha hb

/-- A source that waits at an atomic statement is a strand. -/
theorem waitsStrand (step : stepAt c env m a = some p) (live : a ≠ .terminate)
    (waits : GuardPoints.Waits m a.concerns) : ∃ s, a = .strand s := by
  cases a with
  | terminate => exact absurd rfl live
  | strand s => exact ⟨s, rfl⟩
  | host s =>
    obtain ⟨st, k, dest, ws, next, look, mode⟩ := hostMode step
    obtain ⟨x, o, hd, seen, next', look', mode'⟩ := waits
    obtain rfl := Option.some.inj (look.symm.trans look')
    rw [mode] at mode'
    cases mode'

/-- The host's production is a host effect and no shared one. -/
theorem hostEvents (record : m.record = true) (host : stepAt c env m (.host s) = some p) :
    (∀ e ∈ stepEvents m p, e.shared = false) ∧ ∃ e ∈ stepEvents m p, e.host = true := by
  simp only [stepAt] at host
  split at host
  · obtain ⟨b, rfl, t⟩ := produceTally record host
    obtain ⟨new, tr, each⟩ := StepOrders.orderedEvents t
    rw [show stepEvents m (commit b [.host]) = new from stepEvents_append (n := commit b [.host]) tr]
    constructor
    · intro e he
      have none_ := List.countP_eq_zero.mp ((each .shared (by intro h; cases h)).1.trans (by decide)) e he
      simpa [ordered] using none_
    · obtain ⟨e, he, k⟩ := List.countP_pos_iff.mp
        (show 0 < new.countP (ordered .host) by rw [(each .host (by intro h; cases h)).1]; decide)
      exact ⟨e, he, k⟩
  · cases host

theorem kinds (live : a ≠ .terminate) : (∃ t, a = .strand t) ∨ ∃ t, a = .host t := by
  cases a with
  | terminate => exact absurd rfl live
  | strand t => exact .inl ⟨t, rfl⟩
  | host t => exact .inr ⟨t, rfl⟩

/-! ## Two steps the inputs allow -/

/-- The inputs allow a step of `f` and one of `g`, of different strands, at
`m`, each within the orders, and the one of `f` does not end the execution. -/
structure Allowed (c : C) (env : Env) (f g : StepSource) (m p w : Machine P) : Prop where
  calm : env.exhaust = Exhaust.never
  keep : StrandsKeepApart c env.unterminated
  good : Good c env m
  ne : f.concerns ≠ g.concerns
  liveF : f ≠ .terminate
  liveG : g ≠ .terminate
  first : stepAt c env m f = some p
  second : stepAt c env m g = some w
  still : p.ended = none
  cover : OrdersCover env p
  coverG : OrdersCover env w

theorem count_alike {l l' : List Event} (h : EventsAlike l l') (z : Effect) :
    l.countP (ordered z) = l'.countP (ordered z) := by
  rw [← ReorderEvents.orderedIn_length, ← ReorderEvents.orderedIn_length, h.ordered z]

/-- Events alike use the same objects. -/
theorem used_alike {l l' l'' : List Event} (h : UsedApart l l') (al : EventsAlike l' l'') : UsedApart l l'' := by
  intro e he e' he' o v v' k k'
  obtain ⟨d, hd, same⟩ := al.mem he' (EvKind.records_of_use k')
  have apart := h e he d hd o v v' k (same.objectUse.trans k')
  rw [EvKind.useApart, ← same.countsHandles, ← same.boundsLife]
  exact apart

namespace Allowed

variable (A : Allowed c env f g m p w)
include A

theorem going : m.ended = none := StepSquare.going A.first

theorem reach : Reaches c env.unterminated.unordered (Machine.start c) m :=
  reaches_unterminated A.good.reached A.going

theorem one : stepAt c env.unterminated.unordered m f = some p :=
  stepAt_unterminated (openOrdersAllowEveryStep C P c env m p f A.first) A.liveF

theorem two : stepAt c env.unterminated.unordered m g = some w :=
  stepAt_unterminated (openOrdersAllowEveryStep C P c env m w g A.second) A.liveG

theorem reachP : Reaches c env.unterminated.unordered (Machine.start c) p := A.reach.tail A.one

theorem record : m.record = true := (FrameStep.inv_reaches A.reach (FrameStep.inv_start c)).record

theorem premises : HandlePremises c env.unterminated := ⟨A.keep.counted, A.keep.places, A.keep.stored⟩

/-- No effect of one kind is taken by both. -/
theorem only (hz : z ≠ .inner) (old : ∀ o, z = .handleEnd o → m.obj? o ≠ none)
    (first : 0 < (stepEvents m p).countP (ordered z)) : (stepEvents m w).countP (ordered z) = 0 :=
  exclusive A.good.reached A.first A.second A.liveF A.liveG A.cover A.ne hz old first

theorem oneShares {e e' : Event} (he : e ∈ stepEvents m p) (shared : e.shared = true)
    (he' : e' ∈ stepEvents m w) : e'.shared = false := by
  have none_ := A.only (z := .shared) (by intro h; cases h) (fun o k => by cases k)
    (List.countP_pos_iff.mpr ⟨e, he, shared⟩)
  simpa [ordered] using List.countP_eq_zero.mp none_ e' he'

theorem pointShares (waits : GuardPoints.Waits m f.concerns) : ∃ e ∈ stepEvents m p, e.shared = true := by
  have one := A.one
  obtain ⟨s, eq⟩ := waitsStrand A.first A.liveF waits
  rw [eq] at one waits
  obtain ⟨x, o, hd, seen, next, look, mode⟩ := waits
  obtain ⟨reads, G⟩ := GuardPoints.point A.keep.guards A.reach one look mode
  obtain ⟨e, he, kind⟩ := G.effect
  exact ⟨e, he, by simp [Event.shared, kind]⟩

/-! ### The second step after the first -/

/-- The second source steps after the first. -/
theorem follows (plain : ¬ GuardPoints.Waits m g.concerns)
    (how : GuardPoints.Waits m f.concerns ∨ ∃ t, g = .strand t) :
    ∃ q, stepAt c env.unterminated.unordered p g = some q ∧
      (GuardPoints.Waits m f.concerns → EventsAlike (stepEvents p q) (stepEvents m w)) := by
  have ne : g.concerns ≠ f.concerns := fun h => A.ne h.symm
  have one := A.one
  by_cases waits : GuardPoints.Waits m f.concerns
  · obtain ⟨s, eq⟩ := waitsStrand A.first A.liveF waits
    rw [eq] at one ne waits
    obtain ⟨q, S⟩ := StepAfter.afterPoint A.keep.guards rfl A.reach one waits A.two A.liveG ne plain
    exact ⟨q, S.stepN, fun _ => S.events⟩
  · obtain ⟨t, eq⟩ := how.resolve_left waits
    have two := A.two
    rw [eq] at two plain ne ⊢
    obtain ⟨q, step⟩ := StepAfter.strandAfter A.good.safe rfl A.reach one two ne plain A.still
    exact ⟨q, step, fun h => absurd h waits⟩

theorem start (plain : ¬ GuardPoints.Waits m g.concerns) : ∃ x y, Start c env.unterminated f g m p x y := by
  obtain ⟨_, _, x, hx⟩ := takes A.good.reached A.first A.liveF
  obtain ⟨_, _, y, hy⟩ := takes A.good.reached A.second A.liveG
  exact ⟨x, y, A.good.safe, A.keep.values, A.keep.guards, A.premises, A.reach, A.one, ⟨w, A.two⟩, A.liveF, A.liveG,
    A.ne, A.still, plain, hx, hy⟩

/-- After the point of an atomic statement the second step has no shared
effect. -/
theorem quietAfterPoint (waits : GuardPoints.Waits m f.concerns)
    (alike : EventsAlike (stepEvents p q) (stepEvents m w)) {e' : Event} (he' : e' ∈ stepEvents p q) :
    e'.shared = false := by
  obtain ⟨e, he, shared⟩ := A.pointShares waits
  cases some_ : e'.kind.records with
  | true =>
    cases k : e'.kind with
    | window _ => simp [Event.shared, k]
    | _ => rw [k] at some_; cases some_
  | false =>
    obtain ⟨d, hd, same⟩ := alike.symm.mem he' some_
    have quiet := A.oneShares he shared hd
    rcases same with same | ⟨_, _, _, k, _⟩
    · rw [← Event.shared_clear, same, Event.shared_clear]
      exact quiet
    · simp [Event.shared, k]

/-- Where the second step does not depend on the first, it is the one taken at
the first machine. -/
theorem beside {x y : Strand P} (T : Pair c env.unterminated f g m p q x y) :
    UsedApart (stepEvents m p) (stepEvents m w) ∧
      Side (AlikeOwing fun _ => true) c env.unterminated g p q m w := by
  obtain ⟨beside, use⟩ := beside_of (n := m) A.reach A.one (.inr ⟨rfl, rfl⟩) T.second A.liveG T.mayPass
  obtain ⟨w', S⟩ := carry frameRepeatsRecounted A.premises beside use (O := fun _ => true) (fun _ _ => rfl)
    fun _ _ => rfl
  obtain rfl := Option.some.inj (S.stepN.symm.trans A.two)
  exact ⟨used_alike use.symm S.events.symm, S⟩

/-! ### Either step first -/

/-- The labels let the two steps be exchanged where the second has no shared
effect after the first. -/
theorem exchangeOf (plain : ¬ GuardPoints.Waits m g.concerns) (open_ : w.ended = none)
    (how : GuardPoints.Waits m f.concerns ∨ ((∃ t, g = .strand t) ∧ ∀ e ∈ stepEvents m p, e.shared = false)) :
    (⟨stepLabelOf m p f, []⟩ : DrainedLabel).MayExchange ⟨stepLabelOf m w g, []⟩ := by
  obtain ⟨q, second, alike⟩ := A.follows plain (how.imp id (·.1))
  obtain ⟨x, y, S⟩ := A.start plain
  have T : Pair c env.unterminated f g m p q x y := ⟨S, second, fun e he e' he' shared shared' => by
    rcases how with waits | ⟨_, none_⟩
    · rw [A.quietAfterPoint waits (alike waits) he'] at shared'
      cases shared'
    · rw [none_ e he] at shared
      cases shared⟩
  obtain ⟨_, B⟩ := A.beside T
  have runs := ReorderEvents.runningEvents A.reachP second A.liveG (B.ended.symm.trans open_)
  exact DrainedLabel.MayExchange.congr (x := ⟨stepLabelOf m p f, []⟩) (y := ⟨stepLabelOf p q g, []⟩) (.refl _)
    ⟨B.label.symm, rfl⟩ (DrainedLabel.mayExchange_iff.mpr ⟨T.mayPass, runs⟩)

theorem exchange (B : Allowed c env g f m w p) :
    (⟨stepLabelOf m p f, []⟩ : DrainedLabel).MayExchange ⟨stepLabelOf m w g, []⟩ := by
  by_cases wf : GuardPoints.Waits m f.concerns
  · refine A.exchangeOf (fun wg => ?_) B.still (.inl wf)
    obtain ⟨e, he, shared⟩ := A.pointShares wf
    obtain ⟨e', he', shared'⟩ := B.pointShares wg
    rw [A.oneShares he shared he'] at shared'
    cases shared'
  by_cases wg : GuardPoints.Waits m g.concerns
  · exact (B.exchangeOf wf A.still (.inl wg)).symm
  have hosts : ∀ {t t' : StrandId}, f = .host t → g = .host t' → False := by
    intro t t' ef eg
    have first := A.first
    have second := A.second
    rw [ef] at first
    rw [eg] at second
    obtain ⟨e, he, host⟩ := (hostEvents A.record first).2
    obtain ⟨e', he', host'⟩ := (hostEvents A.record second).2
    have none_ := A.only (z := .host) (by intro h; cases h) (fun o k => by cases k)
      (List.countP_pos_iff.mpr ⟨e, he, host⟩)
    exact List.countP_eq_zero.mp none_ e' he' host'
  rcases kinds A.liveG with own | ⟨t, host⟩
  · by_cases quiet : ∀ e ∈ stepEvents m p, e.shared = false
    · exact A.exchangeOf wg B.still (.inr ⟨own, quiet⟩)
    · obtain ⟨e, he, shared⟩ : ∃ e ∈ stepEvents m p, e.shared = true := Classical.byContradiction fun no =>
        quiet fun e he => by
          cases h : e.shared with
          | false => rfl
          | true => exact absurd ⟨e, he, h⟩ no
      refine (B.exchangeOf wf A.still (.inr ⟨?_, fun e' he' => A.oneShares he shared he'⟩)).symm
      refine (kinds A.liveF).resolve_right fun ⟨t, host⟩ => ?_
      have first := A.first
      rw [host] at first
      rw [(hostEvents A.record first).1 e he] at shared
      cases shared
  · have second := A.second
    rw [host] at second
    exact (B.exchangeOf wf A.still (.inr
      ⟨(kinds A.liveF).resolve_right fun ⟨t', h⟩ => hosts h host, (hostEvents A.record second).1⟩)).symm

/-! ### The orders -/

/-- Of each kind, only one of the two steps takes effects. -/
theorem single (use : UsedApart (stepEvents m p) (stepEvents m w)) (hz : z ≠ .inner) :
    (stepEvents m p).countP (ordered z) = 0 ∨ (stepEvents m w).countP (ordered z) = 0 := by
  rcases Nat.eq_zero_or_pos ((stepEvents m p).countP (ordered z)) with none_ | first
  · exact .inl none_
  rcases Nat.eq_zero_or_pos ((stepEvents m w).countP (ordered z)) with none_ | second
  · exact .inr none_
  refine .inr (A.only hz (fun o eq absent => ?_) first)
  subst eq
  obtain ⟨e, he, k⟩ := List.countP_pos_iff.mp first
  obtain ⟨e', he', k'⟩ := List.countP_pos_iff.mp second
  have k : e.kind = .handleEnd o := eq_of_beq k
  have k' : e'.kind = .handleEnd o := eq_of_beq k'
  have both : Both (stepEvents m p) (stepEvents m w) o :=
    ⟨⟨e, he, false, by rw [k]; rfl⟩, e', he', false, by rw [k']; rfl⟩
  have there := HandleRoom.uses_here A.premises A.reach A.one A.liveF (use.lives both) he
    (v := false) (by rw [k]; rfl)
  simp [Machine.outstanding, absent] at there

/-- The second step, taken alike after the first, is in its turn there. -/
theorem turned (use : UsedApart (stepEvents m p) (stepEvents m w))
    (step : stepAt c env.unterminated.unordered p g = some y) (events : EventsAlike (stepEvents p y) (stepEvents m w))
    (origin : p.originOf g.concerns = m.originOf g.concerns) : stepAt c env p g = some y := by
  refine turnKept A.calm A.good.reached A.second A.first A.liveG A.liveF A.coverG (fun h => A.ne h.symm) step
    (fun z => count_alike events z) origin fun o ends absent => Classical.byContradiction fun there => ?_
  obtain ⟨e, he, k⟩ := ObjectBirths.created A.record A.one (.inl ⟨absent, there⟩)
  obtain ⟨e', he', k'⟩ := List.countP_pos_iff.mp ends
  have k' : e'.kind = .handleEnd o := eq_of_beq k'
  exact (use.lives ⟨⟨e, he, false, by rw [k]; rfl⟩, e', he', false, by rw [k']; rfl⟩ e he).1 k

/-- The orders cover the machine after both. -/
theorem covered (use : UsedApart (stepEvents m p) (stepEvents m w))
    (step : stepAt c env.unterminated.unordered p g = some y)
    (events : EventsAlike (stepEvents p y) (stepEvents m w)) : OrdersCover env y := by
  have le : ∀ z, z ≠ .inner → taken y z ≤ (order env z).length := by
    intro z hz
    have tp := (takes A.good.reached A.first A.liveF).1 z hz
    have tw := (takes A.good.reached A.second A.liveG).1 z hz
    have ty := (takes (env := env.unterminated.unordered) A.reachP step A.liveG).1 z hz
    rw [count_alike events z] at ty
    have cp := taken_covered A.cover z
    have cw := taken_covered A.coverG z
    rcases A.single use hz with h | h <;> omega
  refine ⟨le .shared (by intro h; cases h), le .host (by intro h; cases h), le .ending (by intro h; cases h),
    fun o ob mem => ?_⟩
  have bound := le (.handleEnd o) (by intro h; cases h)
  have look := Machine.obj?_of_mem (creationFresh C P c _ y (A.reachP.tail step)) mem
  change endedOf y o ≤ _ at bound
  rw [endedOf_of look] at bound
  exact bound

/-- The external history after both: that of the first machine, then the host
events of the first step and of the second. -/
theorem external (step : stepAt c env.unterminated.unordered p g = some y)
    (events : EventsAlike (stepEvents p y) (stepEvents m w)) :
    history y.trace =
      history m.trace ++ ((stepEvents m p).filter Event.host ++ (stepEvents m w).filter Event.host) := by
  have same : (stepEvents p y).filter Event.host = (stepEvents m w).filter Event.host := by
    have same := events.ordered .host
    rwa [ReorderEvents.orderedIn_host, ReorderEvents.orderedIn_host] at same
  unfold history
  rw [StepSquare.traced A.reachP step, StepSquare.traced A.reach A.one, List.filter_append, List.filter_append,
    same, List.append_assoc]

end Allowed

theorem no_hosts {l : List Event} (h : l.countP (ordered .host) = 0) : l.filter Event.host = [] := by
  rw [List.countP_eq_length_filter] at h
  exact List.eq_nil_of_length_eq_zero h

/-! ## The records after both -/

/-- A strand owes no end of life of an object that has a handle. -/
theorem strip_self {O : ObjId → Bool} (reach : Reaches c env (Machine.start c) n)
    (pos : ∀ o, O o = true → 0 < n.outstanding o) (s : StrandId) :
    (n.strand? s).map (strip O) = (n.strand? s).map Strand.unrecorded := by
  cases look : n.strand? s with
  | none => rfl
  | some st =>
    have all : st.pending.filter (keeps O) = st.pending := List.filter_eq_self.mpr fun q hq => by
      cases q with
      | release | drop => rfl
      | endOfLife o r =>
        cases h : O o with
        | false => simp [keeps, h]
        | true =>
          obtain ⟨ob, look', _, zero⟩ := due_of_owed reach (List.mem_of_find?_eq_some look) hq
          have := pos o h
          rw [outstanding_some look'] at this
          omega
    exact congrArg (fun l => some { st with pending := l, windows := [] }) all

theorem _root_.Kernel.stepsCommute : StepsCommute := by
  intro C P _ c env m ma mb a b calm keep good ne ha hb
  obtain ⟨stepA, openA, coverA⟩ := innerStep_some.mp ha
  obtain ⟨stepB, openB, coverB⟩ := innerStep_some.mp hb
  have liveA : a ≠ .terminate := by
    rintro rfl
    exact StepSquare.stops stepA openA
  have liveB : b ≠ .terminate := by
    rintro rfl
    exact StepSquare.stops stepB openB
  have apart := concerned good.reached (openOrdersAllowEveryStep C P c env m ma a stepA)
    (openOrdersAllowEveryStep C P c env m mb b stepB) liveA liveB ne
  have A : Allowed c env a b m ma mb :=
    ⟨calm, keep, good, apart, liveA, liveB, stepA, stepB, openA, coverA, coverB⟩
  have B : Allowed c env b a m mb ma :=
    ⟨calm, keep, good, apart.symm, liveB, liveA, stepB, stepA, openB, coverB, coverA⟩
  obtain ⟨use, y, y', SA, SB, al⟩ := square frameRepeatsRecounted eventsStayWithTheirStrand A.premises A.reach A.one
    A.two liveA liveB (A.exchange B) fun _ _ => rfl
  have pos : ∀ o, Both (stepEvents m ma) (stepEvents m mb) o → 0 < y.outstanding o := by
    intro o both
    by_cases ends : 0 < stepEnds m mb o
    · have none_ : stepEnds m ma o = 0 := by
        rcases A.single use (z := .handleEnd o) (by intro h; cases h) with h | h
        · exact h
        · have h : stepEnds m mb o = 0 := h
          omega
      have left := HandleRoom.count_after SA.reachN SA.stepN (counted_after A.premises SA liveA use both)
        fun e => by
          rw [ends_alike SA.events] at e
          omega
      unfold Machine.outstanding at left ⊢
      rw [al.objects]
      exact left
    · exact HandleRoom.count_after SB.reachN SB.stepN (counted_after A.premises SB liveB use.symm both.symm)
        fun e => by
          rw [ends_alike SB.events] at e
          exact absurd e ends
  have strands : ∀ s, SameStrand (y.strand? s) (y'.strand? s) := by
    intro s
    have same : (y.strand? s).map (strip (shares (stepEvents m ma) (stepEvents m mb))) =
        (y'.strand? s).map (strip (shares (stepEvents m ma) (stepEvents m mb))) := al.strands s
    show (y.strand? s).map Strand.unrecorded = (y'.strand? s).map Strand.unrecorded
    rw [← strip_self (SB.reachN.tail SB.stepN) (fun o h => pos o (shares_iff.mp h)),
      ← strip_self (SA.reachN.tail SA.stepN) (fun o h => by
        have := pos o (shares_iff.mp h)
        unfold Machine.outstanding at this ⊢
        rw [← al.objects]
        exact this)]
    exact same
  have external : history y.trace = history y'.trace := by
    rw [A.external SB.stepN SB.events, B.external SA.stepN SA.events]
    rcases A.single use (z := .host) (by intro h; cases h) with h | h <;> rw [no_hosts h] <;> simp
  refine ⟨y, y',
    innerStep_some.mpr ⟨A.turned use SB.stepN SB.events SB.origin, SB.ended.trans openB,
      A.covered use SB.stepN SB.events⟩,
    innerStep_some.mpr ⟨B.turned use.symm SA.stepN SA.events SA.origin, SA.ended.trans openA,
      B.covered use.symm SA.stepN SA.events⟩, ?_⟩
  exact {
    store := al.store
    acts := al.acts
    bindingEnds := al.bindingEnds
    objects := al.objects
    walks := al.walks
    strands := strands
    counts := al.counts
    members := al.members
    record := al.record
    ended := al.ended
    shared := al.shared
    hostDone := al.hostDone
    ends := al.ends
    events := al.events
    external := external }

end Kernel.CommutingSteps
