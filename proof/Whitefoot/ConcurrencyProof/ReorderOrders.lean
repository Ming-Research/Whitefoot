module

public import Whitefoot.ConcurrencyProof.HandleOrder
public import Whitefoot.ConcurrencyProof.MemberObjects
public import Whitefoot.ConcurrencyProof.ReorderPairs
public import Whitefoot.ConcurrencyProof.StepOrders

/-!
# The orders of a rearranged execution (#1870)

The inputs' orders name, at the places an execution's effects took, the
origins of those effects in its trace (`agrees`). So each order is the origins
of the execution's effects of its kind and then what is left of it
(`splits`), and the orders of a rearranged execution are the origins of its
effects in their new places and then the same rest (`rest`). A step in turn
with every order open is one under given inputs where they name its origin at
each place its effects take (`stepAt_named`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel
namespace ReorderOrders

open StepCounts StepOrders ReorderItems ReorderPairs ReorderEvents

/-- The inputs' order of an effect. -/
def order (I : Inputs) : Effect → List StrandId
  | .inner => []
  | .shared => I.sharedOrder
  | .host => I.hostOrder
  | .handleEnd o => I.handleEndOrder o
  | .ending => I.firstEnd

/-- The origins of the effects of one kind among events. -/
def origins (x : Effect) (t : List Event) : List StrandId := (t.filter (ordered x)).map (·.origin)

theorem origins_append (x : Effect) (t u : List Event) : origins x (t ++ u) = origins x t ++ origins x u := by
  simp only [origins, List.filter_append, List.map_append]

theorem origins_length (x : Effect) (t : List Event) : (origins x t).length = t.countP (ordered x) := by
  rw [origins, List.length_map, List.countP_eq_length_filter]

theorem order_readBack {env : Env} {x : Effect} (hx : x ≠ .inner) (t : List Event) (tail : Inputs) :
    order (env.readBack t tail).inputs x = origins x t ++ order tail x := by
  cases x with
  | inner => exact absurd rfl hx
  | shared => rfl
  | host => rfl
  | handleEnd o => rfl
  | ending => rfl

/-- What is left of the inputs' orders after the effects of `t`. -/
def rest (I : Inputs) (t : List Event) : Inputs :=
  { I with
    hostOrder := I.hostOrder.drop (t.countP (ordered .host))
    sharedOrder := I.sharedOrder.drop (t.countP (ordered .shared))
    handleEndOrder := fun o => (I.handleEndOrder o).drop (t.countP (ordered (.handleEnd o)))
    firstEnd := I.firstEnd.drop (t.countP (ordered .ending)) }

theorem order_rest {I : Inputs} {x : Effect} (hx : x ≠ .inner) (t : List Event) :
    order (rest I t) x = (order I x).drop (t.countP (ordered x)) := by
  cases x with
  | inner => exact absurd rfl hx
  | shared => rfl
  | host => rfl
  | handleEnd o => rfl
  | ending => rfl

/-! ## Lists an order names -/

/-- An order names each entry of a list at its place, or is used up there. -/
def Names (l ord : List StrandId) : Prop := ∀ (i : Nat) (o : StrandId), l[i]? = some o → namesNext o ord[i]? = true

theorem names_append {l new ord : List StrandId} :
    Names (l ++ new) ord ↔ Names l ord ∧ Names new (ord.drop l.length) := by
  constructor
  · intro h
    refine ⟨fun i o at' => h i o ?_, fun i o at' => ?_⟩
    · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp at').1]
      exact at'
    · rw [List.getElem?_drop]
      refine h (l.length + i) o ?_
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact at'
  · rintro ⟨h, g⟩ i o at'
    by_cases less : i < l.length
    · rw [List.getElem?_append_left less] at at'
      exact h i o at'
    · rw [List.getElem?_append_right (by omega)] at at'
      have named := g (i - l.length) o at'
      rw [List.getElem?_drop] at named
      have e : l.length + (i - l.length) = i := by omega
      rwa [e] at named

theorem Names.split {l ord : List StrandId} (h : Names l ord) (long : l.length ≤ ord.length) :
    ord = l ++ ord.drop l.length := by
  have first : ord.take l.length = l := by
    apply List.ext_getElem?
    intro i
    by_cases less : i < l.length
    · rw [List.getElem?_take_of_lt less, List.getElem?_eq_getElem less]
      have named := h i _ (List.getElem?_eq_getElem less)
      have short : i < ord.length := by omega
      rw [List.getElem?_eq_getElem short] at named ⊢
      have same : ord[i] = l[i] := by simpa [namesNext] using named
      rw [same]
    · rw [List.getElem?_eq_none (by rw [List.length_take]; omega), List.getElem?_eq_none (by omega)]
  calc ord = ord.take l.length ++ ord.drop l.length := (List.take_append_drop _ _).symm
    _ = l ++ ord.drop l.length := by rw [first]

/-! ## A step's turn and the names of an order -/

variable {C P Q : Type} [Code C P] {c : C} {env E : Env} {l m n u v : Machine P} {s t : StrandId}
  {src : StepSource} {x : Effect} {o : ObjId} {e : Event} {w w' : List Item}

theorem named_of_turn (h : StepOrders.Counted m) (live : m.ended = none) (hx : x ≠ .inner)
    (there : ∀ o, x = .handleEnd o → m.obj? o ≠ none) {k : Nat} (turn : inTurn E m s k x = true) :
    namesNext (m.originOf s) ((order E.inputs x)[m.trace.toList.countP (ordered x) + k]?) = true := by
  cases x with
  | inner => exact absurd rfl hx
  | shared =>
    rw [← h.shared]
    exact turn
  | host =>
    rw [← h.host]
    simp only [inTurn, Bool.and_eq_true] at turn
    exact turn.1
  | handleEnd o =>
    cases found : m.obj? o with
    | none => exact absurd found (there o rfl)
    | some ob =>
      rw [← h.handles o, endedOf_of found]
      simp only [inTurn, found] at turn
      exact turn
  | ending =>
    rw [← h.ends live]
    exact turn

theorem turn_of_named (h : StepOrders.Counted m) (live : m.ended = none) {k : Nat} (hx : x ≠ .inner)
    (named : namesNext (m.originOf s) ((order E.inputs x)[m.trace.toList.countP (ordered x) + k]?) = true)
    (room : x = .host → terminatesBy E (m.hostDone + k) = false) : inTurn E m s k x = true := by
  cases x with
  | inner => rfl
  | shared =>
    rw [← h.shared] at named
    exact named
  | host =>
    rw [← h.host] at named
    simp only [inTurn, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨named, room rfl⟩
  | handleEnd o =>
    simp only [inTurn]
    split
    · rename_i ob found
      rw [← h.handles o, endedOf_of found] at named
      exact named
    · rfl
  | ending =>
    rw [← h.ends live] at named
    exact named

/-- A step ends handles of objects that were there. -/
theorem endsOld (hp : CleanupPremises c env) (reach : Reaches c env.unordered (Machine.start c) m)
    (step : stepAt c env.unordered m src = some n) (he : e ∈ stepEvents m n)
    (ends : ordered (.handleEnd o) e = true) : m.obj? o ≠ none := by
  have kind : e.kind = .handleEnd o := by simpa [ordered] using ends
  obtain ⟨j, low, hj⟩ := HandleOrder.step_index he
  obtain ⟨s, x, before, _, look, here, _⟩ := HandleOrder.origin (o := o) reach step low hj
    (by rw [kind]; simp [EvKind.usesObject, EvKind.objectUse])
  have from' := here.src
  rw [kind] at from'
  cases from' with
  | idle h =>
    have no := h o
    simp [EvKind.usesObject, EvKind.objectUse] at no
  | handleEnd _ there =>
    rcases there with there | held
    · exact there
    · obtain ⟨_, found, _⟩ := heldObjectsLive C P c env.unordered m reach (fun m₀ p => hp.counted m₀ p.1)
        x (List.mem_of_find?_eq_some look) o (.inl held)
      rw [found]
      simp

/-- Under inputs that give a step its turn, their orders name the step's
origin at the places of its effects. -/
theorem stepNames (hp : CleanupPremises c env) (same : E.unordered = env.unordered)
    (reach : Reaches c E (Machine.start c) m) (step : stepAt c E m src = some n) (no : src ≠ .terminate)
    (hx : x ≠ .inner) :
    Names (origins x (stepEvents m n)) ((order E.inputs x).drop (m.trace.toList.countP (ordered x))) := by
  have reach' := reaches_unordered reach
  have step' := openOrdersAllowEveryStep C P c E m n src step
  rw [same] at reach' step'
  have counted := ReorderItems.counted reach
  obtain ⟨b, es, rfl, tally, live, turn⟩ := stepTally counted.record step no
  obtain ⟨new, tr, each⟩ := orderedEvents tally
  have eq : stepEvents m (commit b es) = new := stepEvents_append (n := commit b es) tr
  rw [eq]
  intro i o' at'
  rw [origins, List.getElem?_map, Option.map_eq_some_iff] at at'
  obtain ⟨e, found, rfl⟩ := at'
  have mem := List.mem_filter.mp (List.mem_of_getElem? found)
  have less := (List.getElem?_eq_some_iff.mp found).1
  rw [← List.countP_eq_length_filter, (each x hx).1] at less
  rw [List.getElem?_drop, ((each x hx).2 e mem.1 mem.2).2]
  refine named_of_turn counted live hx (fun o eq' => ?_) (turns.mp turn x i less)
  subst eq'
  exact endsOld hp reach' step' (by rw [eq]; exact mem.1) mem.2

/-- Under inputs that give a step its turn, the host's termination has come at
none of the places its host effects take. -/
theorem stepRoom (reach : Reaches c E (Machine.start c) m) (step : stepAt c E m src = some n)
    (no : src ≠ .terminate) {k : Nat} (less : k < (stepEvents m n).countP (ordered .host)) :
    terminatesBy E (m.hostDone + k) = false := by
  obtain ⟨b, es, rfl, tally, _, turn⟩ := stepTally (ReorderItems.counted reach).record step no
  obtain ⟨new, tr, each⟩ := orderedEvents tally
  rw [stepEvents_append (n := commit b es) tr, (each .host (by simp)).1] at less
  have here := turns.mp turn .host k less
  simp only [inTurn, Bool.and_eq_true, Bool.not_eq_true'] at here
  exact here.2

/-- Every entry of an order at the places of an execution's effects is the
origin of the effect that took it. -/
theorem agrees (hp : CleanupPremises c env) (reach : Reaches c env (Machine.start c) m) :
    ¬ HostTerminated m → ∀ x, x ≠ .inner → Names (origins x m.trace.toList) (order env.inputs x) := by
  refine reaches_invariant (fun m : Machine P => ¬ HostTerminated m →
    ∀ x, x ≠ .inner → Names (origins x m.trace.toList) (order env.inputs x)) ?_ ?_ reach
  · intro _ x _ i o at'
    have empty : origins x (Machine.start c : Machine P).trace.toList = [] :=
      List.eq_nil_of_length_eq_zero ((origins_length x _).trans (start_unordered c x))
    simp [empty] at at'
  · intro m n src reach ih step going x hx
    obtain ⟨no, before⟩ := notTermination reach step going
    rw [trace_step reach step, origins_append, names_append, origins_length]
    exact ⟨ih before x hx, stepNames hp rfl reach step no hx⟩

/-- The count of ends is that of their events, also where the execution
ended. -/
theorem endsCounted (reach : Reaches c env (Machine.start c) m) :
    ¬ HostTerminated m → m.ends = m.trace.toList.countP (ordered .ending) := by
  refine reaches_invariant (fun m : Machine P => ¬ HostTerminated m →
    m.ends = m.trace.toList.countP (ordered .ending)) (fun _ => (start_unordered c .ending).symm) ?_ reach
  intro m n src reach _ step going
  obtain ⟨no, _⟩ := notTermination reach step going
  have counted := ReorderItems.counted reach
  obtain ⟨b, es, rfl, tally, live, _⟩ := stepTally counted.record step no
  obtain ⟨new, tr, each⟩ := orderedEvents tally
  have sum : (commit b es).trace.toList.countP (ordered .ending) =
      m.trace.toList.countP (ordered .ending) + es.count .ending := by
    show b.trace.toList.countP (ordered .ending) = _
    rw [tr, List.countP_append, (each .ending (by simp)).1]
  exact (congrArg (· + es.count .ending) (tally.ends.trans (counted.ends live))).trans sum.symm

theorem listedObject {ob : Obj} (found : m.obj? o = some ob) : (o, ob) ∈ m.objects := by
  unfold Machine.obj? at found
  obtain ⟨⟨o', ob'⟩, at', rfl⟩ := Option.map_eq_some_iff.mp found
  have id : o' = o := by simpa using List.find?_some at'
  subst id
  exact List.mem_of_find?_eq_some at'

/-- Each order is the origins of the execution's effects and a rest. -/
theorem splits (hp : CleanupPremises c env) (reach : Reaches c env (Machine.start c) m)
    (going : ¬ HostTerminated m) (cover : OrdersCover env m) (hx : x ≠ .inner) :
    order env.inputs x = origins x m.trace.toList ++ order (rest env.inputs m.trace.toList) x := by
  have counted := ReorderItems.counted reach
  rw [order_rest hx, ← origins_length]
  refine (agrees hp reach going x hx).split ?_
  rw [origins_length]
  cases x with
  | inner => exact absurd rfl hx
  | shared =>
    rw [← counted.shared]
    exact cover.1
  | host =>
    rw [← counted.host]
    exact cover.2.1
  | ending =>
    rw [← endsCounted reach going]
    exact cover.2.2.1
  | handleEnd o =>
    rw [← counted.handles o]
    cases found : m.obj? o with
    | none => simp [endedOf, found]
    | some ob =>
      rw [endedOf_of found]
      exact cover.2.2.2 o ob (listedObject found)

/-! ## Steps under inputs that name them -/

/-- A step with every order open is one under inputs whose orders name its
origin at each place its effects take, before the host's termination. -/
theorem stepAt_named (quiet : NoExhaustion env) (counted : StepOrders.Counted m)
    (step : stepAt c env.unordered m src = some n) (no : src ≠ .terminate)
    (named : ∀ x k, x ≠ .inner → k < (stepEvents m n).countP (ordered x) →
      namesNext (m.originOf src.concerns)
        ((order env.inputs x)[m.trace.toList.countP (ordered x) + k]?) = true ∧
      (x = .host → terminatesBy env (m.hostDone + k) = false)) : stepAt c env m src = some n := by
  have live := live_of_step step
  have calm : m.exhausted env = false := not_exhausted quiet m
  have turn : ∀ (b : Machine P) (es : List Effect), n = commit b es → Tally src.concerns m b es →
      stepInTurn env m src.concerns es = true := by
    rintro b es rfl tally
    obtain ⟨new, tr, each⟩ := orderedEvents tally
    refine turns.mpr fun x k less => ?_
    by_cases hx : x = .inner
    · subst hx
      rfl
    · rw [stepEvents_append (n := commit b es) tr] at named
      obtain ⟨name, room⟩ := named x k hx (by rw [(each x hx).1]; exact less)
      exact turn_of_named counted live hx name room
  cases src with
  | terminate => exact absurd rfl no
  | strand s =>
    simp only [stepAt] at step ⊢
    obtain ⟨b, es, raw⟩ := stepBy_next step
    simp only [stepBy, raw] at step
    split at step
    · cases step
      exact stepBy_of_turn (env := env) rfl calm raw (turn b es rfl (strandTally counted.record raw))
    · cases step
  | host s =>
    simp only [stepAt] at step ⊢
    split at step
    · obtain ⟨b, eq, tally⟩ := produceTally counted.record step
      have may : m.hostMay env = true := by simp [Machine.hostMay, live, calm]
      rw [ite_eq_left may]
      exact produceStep_of_turn (env := env) rfl rfl (turn b _ eq tally) step
    · cases step

/-- An execution with every order open whose steps are serial is one under
the orders its trace gives. -/
theorem serialBack (quiet : NoExhaustion env) (h : SerialReaches c env.unordered u v) :
    Reaches c env.unordered (Machine.start c) u → ∀ tail,
      SerialReaches c (env.readBack v.trace.toList tail) u v := by
  induction h with
  | refl => exact fun _ _ => .refl _
  | step u u' v src early step path ih =>
    intro reach tail
    have reach' := reach.tail step
    refine .step u u' v src early ?_ (ih reach' tail)
    obtain ⟨new, eq⟩ := (ReorderTree.keepsPath path.reaches reach').trace
    rw [← eq, readBack_append]
    exact stepAt_readBack quiet (ReorderItems.counted reach) step _

/-- The ordered events late steps add have late origins. -/
theorem lateEvents (h : LateReaches c env.unordered l u v) :
    Reaches c env.unordered (Machine.start c) u → v.ended = none → ∃ new, v.trace.toList = u.trace.toList ++ new ∧
      ∀ e ∈ new, ∀ x, x ≠ .inner → ordered x e = true → AfterIncomplete l e.origin := by
  induction h with
  | refl => exact fun _ _ => ⟨[], (List.append_nil _).symm, fun _ h => by cases h⟩
  | step u u' v src late step path ih =>
    intro reach live
    obtain ⟨new, eq, each⟩ := ih (reach.tail step) live
    refine ⟨stepEvents u u' ++ new, by rw [eq, trace_step reach step, List.append_assoc], ?_⟩
    have live' := Lineage.openOfReaches (LateSteps.latePath path) live
    have no : src ≠ .terminate := by
      rintro rfl
      simp only [stepAt] at step
      split at step
      · obtain ⟨_, _, _, _, _, _, _, ended⟩ := terminated (ReorderItems.counted reach).record step
        rw [ended] at live'
        cases live'
      · cases step
    intro e he x hx is
    rcases List.mem_append.mp he with he | he
    · rw [(orderedOrigins reach step no he hx is).2]
      exact late
    · exact each e he x hx is

/-! ## The orders of exchanged items -/

/-- The ordered effects of a list of items. -/
abbrev effects (x : Effect) (w : List Item) : List Event := w.flatMap fun i => orderedIn x i.label.events

theorem originsSwap (swaps : Swaps (fun i j : Item => Exchangeable m i.origin j.origin) w w')
    (fits : ∀ i ∈ w, Fit i) (hx : x ≠ .inner) :
    Swaps (Exchangeable m) ((effects x w).map (·.origin)) ((effects x w').map (·.origin)) := by
  rw [List.map_flatMap, List.map_flatMap]
  refine (swaps.among fits).flatMap _ ?_
  rintro i j ⟨apart, fitI, fitJ⟩ a ha b hb
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp hb
  obtain ⟨e, old, is, rfl⟩ := mem_orderedIn he
  obtain ⟨e', old', is', rfl⟩ := mem_orderedIn he'
  show Exchangeable m e.origin e'.origin
  rw [fitI.origin e old x hx is, fitJ.origin e' old' x hx is']
  exact apart

/-- Exchanged items make their host events in an order the exchanges allow. -/
theorem hostsSwap
    (swaps : Swaps (fun i j : Item => i.label.MayExchange j.label ∧ Exchangeable m i.origin j.origin) w w')
    (fits : ∀ i ∈ w, Fit i) :
    Swaps (fun a b : Event => Exchangeable m a.origin b.origin ∧ ¬ HostConflict a.kind b.kind)
      (effects .host w) (effects .host w') := by
  refine (swaps.among fits).flatMap _ ?_
  rintro i j ⟨⟨pass, apart⟩, fitI, fitJ⟩ a ha b hb
  rw [orderedIn_host] at ha hb
  obtain ⟨ha, is⟩ := List.mem_filter.mp ha
  obtain ⟨hb, is'⟩ := List.mem_filter.mp hb
  refine ⟨?_, ?_⟩
  · rw [fitI.origin a ha .host (by simp) is, fitJ.origin b hb .host (by simp) is']
    exact apart
  · rintro ⟨p, hp, q, hq, over, writes⟩
    obtain ⟨d, hd, kd⟩ := fitI.hosts a ha p hp
    obtain ⟨d', hd', kd'⟩ := fitJ.hosts b hb q hq
    obtain ⟨none, none'⟩ := pass.1.2.1 d hd d' hd' p q kd kd' over
    rw [none, none'] at writes
    cases writes

end ReorderOrders
end Kernel
