import Whitefoot.ConcurrencyProof.HandleOrder
import Whitefoot.ConcurrencyProof.MemberCleanup

/-!
# What a step does with an object, judged at the machine it is taken from (#1958)

An access to an object's state (`StateUse`) and an event that uses an object
(`ObjectUse`) each say how the object stands before the step: it has no
record, and the step creates it; it has a handle; or it has none left, and the
stepping strand owes its end of life or the release of its state (`Over`).
Two steps beside each other thus use one object only where both find it with a
handle, but for two that both owe its cleanup.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for part L12's simulation.
-/

namespace Kernel
namespace MemberObjects

open StepUses HandleOrder HandlePlaces StepHistory HeldLive

variable {C P : Type} [Code C P] {c : C} {env : Env} {u n : Machine P} {src : StepSource} {s : StrandId}
  {x : Strand P} {e : Event} {a : Access} {o : ObjId}

/-- The strand's next step is the end of life of `o`, or the release of the
state `o` left at the end of its life. -/
inductive Over (u : Machine P) (x : Strand P) (o : ObjId) : Prop
  | life {r : Option Place} {rest : List Pending} {ob : Obj} (owes : x.pending = .endOfLife o r :: rest)
      (found : u.obj? o = some ob) (live : ob.live = true)
  | release {walk : Owned → List ObjId} {rest : List Pending} {ob : Obj}
      (owes : x.pending = .release ⟨.state o, []⟩ walk :: rest) (found : u.obj? o = some ob)
      (dead : ob.live = false)

/-- The source is a strand whose next step is the end of life of `o` or the
release of its state. -/
def Owing (u : Machine P) (src : StepSource) (o : ObjId) : Prop :=
  ∃ s x, src = .strand s ∧ u.strand? s = some x ∧ Over u x o

theorem inv (reach : Reaches c env (Machine.start c) u) : OtherStep.Inv u :=
  .path reach (.start c)

/-- An object whose cleanup is owed next has no handle. -/
theorem Over.zero (reach : Reaches c env (Machine.start c) u) (mem : x ∈ u.strands) (h : Over u x o) :
    OtherStep.Zero u o := by
  cases h with
  | life owes => exact (inv reach).owes x mem _ (by rw [owes]; exact List.mem_cons_self)
  | release owes found dead => exact ⟨_, found, (inv reach).dead _ _ found dead⟩

theorem not_zero (counted : HeldLive.Counted u o) : ¬ OtherStep.Zero u o := by
  rintro ⟨ob, found, zero⟩
  obtain ⟨ob', found', nz⟩ := counted
  cases found.symm.trans found'
  exact nz zero

/-- What a strand's atomic statement holds, or the one it is a member within,
has a handle. -/
theorem reach_counted (reach : Reaches c env (Machine.start c) u) (counted : HandlesCountedIn u) (all : All u)
    (mem : x ∈ u.strands) (active : x.completed = false) (holds : o ∈ x.reach.holding) : HeldLive.Counted u o := by
  obtain ⟨z, hz, held, _⟩ := holderPrefixesMembers C P c env u reach x mem active o holds
  exact heldCounted counted (all z hz o (.inl held)) hz (.inl held)

/-- Each place an owed end of life gives a state to is one the strand
reaches. -/
def Receives (u : Machine P) : Prop :=
  ∀ x ∈ u.strands, ∀ i p, Pending.endOfLife i (some p) ∈ x.pending → ∀ o, p.root = .state o → o ∈ x.reach.holding

theorem index (he : e ∈ stepEvents u n) : ∃ j, u.trace.size ≤ j ∧ n.trace[j]? = some e := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem he
  unfold stepEvents at hi
  rw [List.getElem?_drop, Array.getElem?_toList] at hi
  exact ⟨_, Nat.le_add_right _ _, hi⟩

/-- Every read of a guard's test is one the statement's object admits. -/
theorem test_admitted {hs : List ObjId} (T : Test) : ∀ {s : Store} {acc : List Access} {b : Bool}
    {reads : List Access}, evalTest hs T s acc = .ok (b, reads) → (∀ x ∈ acc, x.admitted hs = true) →
    ∀ x ∈ reads, x.admitted hs = true := by
  induction T with
  | read p k ih =>
    intro s acc b reads ok before
    simp only [evalTest] at ok
    split at ok
    · cases ok
    · have defined : ({ kind := .read, place := p } : Access).defined s hs = true := by assumption
      refine ih _ ok fun x hx => ?_
      rcases List.mem_append.mp hx with hx | hx
      · exact before x hx
      · rw [List.mem_singleton.mp hx]
        exact ChildWrites.defined_admitted defined
    · cases ok
  | result b =>
    intro s acc b' reads ok before
    simp only [evalTest, Except.ok.injEq, Prod.mk.injEq] at ok
    rw [← ok.2]
    exact before
  | outside why =>
    intro s acc b reads ok
    cases ok

/-- A statement takes effect only where no other strand holds an object it
names. -/
theorem test_alone (step : stepAt c env u (.strand s) = some n) (look : u.strand? s = some x)
    (owes : x.pending = []) {t : ObjId} {h : Atomic} {seen : List (Held × Nat)} {next : P}
    (mode : x.mode = .atomic t h seen next) (named : o ∈ h.held t) (all : h.words[seen.length]? = none) :
    ∀ z ∈ u.strands, z.id ≠ s → o ∉ z.holding := by
  intro z hz ne held
  obtain ⟨b, es, raw⟩ := stepBy_next (step : stepBy c env u s = some n)
  obtain ⟨hend, ⟨y, look', active⟩, room⟩ := stepStrand_next_shape raw
  cases Option.some.inj (look.symm.trans look')
  have id : x.id = s := StepWalk.found_id look
  have other : (h.held t).any (fun i => u.strands.any fun y => y.id != x.id && y.holding.contains i) = true :=
    List.any_eq_true.mpr ⟨o, named, List.any_eq_true.mpr ⟨z, hz, by simp [id, ne, held]⟩⟩
  simp only [stepStrand, hend, look, active, room, owes, mode, Bool.false_eq_true, ↓reduceIte, atomicStep, all,
    other] at raw
  cases raw

/-- How a step comes to access the state of object `o`. -/
inductive StateUse (u n : Machine P) (src : StepSource) (o : ObjId) (a : Access) : Prop
  | made (absent : u.obj? o = none) (there : n.obj? o ≠ none)
  | held {x : Strand P} (look : u.strand? src.concerns = some x) (holds : o ∈ x.reach.holding)
  | test {x : Strand P} {t : ObjId} {h : Atomic} {seen : List (Held × Nat)} {next : P}
      (look : u.strand? src.concerns = some x) (mode : x.mode = .atomic t h seen next) (named : o ∈ h.held t) (reads : a.kind = .read)
      (alone : ∀ z ∈ u.strands, z.id ≠ src.concerns → o ∉ z.holding)
  | over (owes : Owing u src o) (shared : ∃ ob, u.obj? o = some ob ∧ ob.kind = .shared)

theorem stateUse (reach : Reaches c env (Machine.start c) u) (step : stepAt c env u src = some n)
    (receives : Receives u) (he : e ∈ stepEvents u n) (kind : e.kind = .access a) (root : a.place.root = .state o) :
    StateUse u n src o a := by
  have named {k : ObjKind} {i : ObjId} (h : k.root i = .state o) : k = .shared ∧ i = o := by
    cases k <;> simp [ObjKind.root] at h
    exact ⟨rfl, h⟩
  obtain ⟨j, low, hj⟩ := index he
  rcases sources reach step with ⟨s, x, rfl, look, path⟩ | ⟨hs, owner, es, tr, each⟩
  · obtain ⟨before, here, seen, _, _⟩ := eventAt path low hj
    have mem := List.mem_of_find?_eq_some look
    have from' := here.src
    rw [kind] at from'
    cases from' with
    | idle _ state =>
      rcases state a rfl o root with held | ⟨i, rest, owes⟩
      · exact .held look (ChildWrites.writeHolding_sub held)
      · exact .held look (receives x mem i a.place (by rw [owes]; exact List.mem_cons_self) o root)
    | row ran split _ =>
      exact .held look (admitted_state (ReplayMatch.rowAdmittedFrom x.reach _ ran.row
        (by simp [RowEvent.accesses]) a (by rw [split]; exact List.mem_append_right _ List.mem_cons_self)) root)
    | made kind' after =>
      obtain ⟨l, d, low', _, hd, dk⟩ := seen _ after
      obtain ⟨_, rfl⟩ := named root
      exact .made (create_new reach step low' hd dk).1 (create_new reach step low' hd dk).2
    | word _ _ _ root' => cases root'.symm.trans root
    | @test o' h seen' next reads prior _ rest owes mode all tested split _ =>
      have at_ : a ∈ reads := by rw [split]; exact List.mem_append_right _ List.mem_cons_self
      have named : o ∈ h.held o' := (admitted_state
        (test_admitted _ tested (fun _ h => absurd h List.not_mem_nil) a at_) root)
      exact .test look mode named (test_kind _ tested (fun _ h => absurd h List.not_mem_nil) a at_)
        (test_alone step look owes mode named all)
    | @release p walk rest owes =>
      rcases (inv reach).owes x mem (.release p walk) (by rw [owes]; exact List.mem_cons_self) with
        ⟨i, b, found, dead, _, eq⟩ | ⟨_, adm⟩
      · subst eq
        obtain ⟨k, rfl⟩ := named root
        rw [k] at owes
        exact .over ⟨_, x, rfl, look, .release owes found dead⟩ ⟨b, found, k⟩
      · exact .held look (ChildWrites.writeHolding_sub (admitted_state adm root))
    | emptied kind' after =>
      obtain ⟨l, d, low', _, hd, dk⟩ := seen _ after
      obtain ⟨k, rfl⟩ := named root
      obtain ⟨s', x', r, rest, ob, eq, look', owes, found, live⟩ := life_new reach step low' hd dk
      cases eq
      exact .over ⟨_, x', rfl, look', .life owes found live⟩ ⟨_, kind', k⟩
  · rw [StepCounts.stepEvents_append tr] at he
    obtain ⟨x, look, mem⟩ := owner o ((each e he).2.1 a kind o root)
    exact .held look (ChildWrites.writeHolding_sub mem)

/-- How a step comes to use object `o` with an event of kind `k`. -/
inductive ObjectUse (u n : Machine P) (src : StepSource) (o : ObjId) (k : EvKind) : Prop
  | made (eq : k = .create o) (absent : u.obj? o = none) (there : n.obj? o ≠ none)
  | counts (eq : k = .share o ∨ k = .atomicBegin o ∨ k = .handleEnd o ∨ k = .close o) (counted : HeldLive.Counted u o)
  | statement {x : Strand P} (eq : (∃ point, k = .atomicEffect o point) ∨ k = .atomicEnd o)
      (look : u.strand? src.concerns = some x)
      (holds : HeldLive.Holds x o) (counted : HeldLive.Counted u o)
  | over {b : Bool} (eq : k = .endOfLife o b) (owes : Owing u src o)

theorem live_counted (h : u.liveAt o = true) {x : HandleHolder} (counted : HandlesCountedIn u)
    (runs : u.ended = none) (held : u.heldAt o x = true) : HeldLive.Counted u o := by
  obtain ⟨ob, found, live⟩ := there_of_live h
  refine ⟨ob, found, ?_⟩
  have := held_pos runs held
  have := counted o ob found live
  omega

theorem root_counted {r : Root} (h : u.liveRoot o r = true) : HeldLive.Counted u o := by
  unfold Machine.liveRoot at h
  cases found : u.obj? o with
  | none => simp [found] at h
  | some ob =>
    simp only [found, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨ob, found, by omega⟩

theorem objectUse (moves : HandlesMove) (reach : Reaches c env (Machine.start c) u)
    (step : stepAt c env u src = some n) (local' : RowsStayLocalIn c env n) (counted : HandlesCountedIn u)
    (counted' : HandlesCountedIn n) (all : All u) (he : e ∈ stepEvents u n) {b : Bool}
    (use : e.kind.objectUse = some (o, b)) : ObjectUse u n src o e.kind := by
  obtain ⟨j, low, hj⟩ := index he
  have runs : u.ended = none := by
    cases h : u.ended with
    | none => rfl
    | some v =>
      have none := endedTakesNoStep C P c env u src (by rw [h]; rfl)
      rw [step] at none
      cases none
  have uses : e.kind.usesObject o = true := by
    unfold EvKind.usesObject
    split
    · rename_i eq
      rw [eq] at use
      cases use
    · simp [use]
  obtain ⟨s, x, before, rfl, look, here, seen, _, _⟩ := origin reach step low hj uses
  have mem := List.mem_of_find?_eq_some look
  have ending (ends : e.kind = .handleEnd o ∨ e.kind = .close o) (there : u.obj? o ≠ none ∨ o ∈ x.holding) :
      HeldLive.Counted u o := by
    have there : u.obj? o ≠ none := by
      rcases there with there | held
      · exact there
      · obtain ⟨_, found, _⟩ := all x mem o (.inl held)
        rw [found]
        simp
    obtain ⟨live, held⟩ := (moves C P c env u n _ reach step counted counted' o).2.2.2.2 there j e low hj ends
    rcases held with held | ⟨p, _, _, _, held, _⟩
    · exact live_counted live counted runs held
    · exact live_counted live counted runs held
  have from' := here.src
  generalize kind : e.kind = ks at from' use ending uses ⊢
  have named {i : ObjId} {d : Bool} (h : ks.objectUse = some (i, d)) : i = o := by
    rw [h] at use
    cases use
    rfl
  cases from' with
  | idle h =>
    rw [h o] at uses
    cases uses
  | row | made | word | test | release | emptied => cases use
  | share _ counted =>
    obtain rfl := named rfl
    exact .counts (.inl rfl) counted
  | begin ran selected =>
    obtain rfl := named rfl
    have id : x.id = s := StepWalk.found_id look
    have rows := local'.1 u x _ _ _ _ _ (by rw [id]; exact ⟨reach, n, step, .refl _⟩) mem ran.mode ran.owes
      ran.frames ran.row
    exact .counts (.inr (.inl rfl)) (root_counted (rows.2.2.2.1 _ selected).2)
  | create fresh there =>
    obtain rfl := named rfl
    exact .made rfl fresh there.there
  | effect mode selected =>
    have eq := named rfl
    have holds : HeldLive.Holds x o := .inr (by rw [mode, ← eq]; exact List.contains_iff_mem.mpr selected)
    exact .statement (.inl ⟨_, by rw [eq]⟩) look holds (heldCounted counted (all x mem o holds) mem holds)
  | complete held =>
    obtain rfl := named rfl
    exact .statement (.inr rfl) look (.inl held) (heldCounted counted (all x mem _ (.inl held)) mem (.inl held))
  | close _ there =>
    obtain rfl := named rfl
    exact .counts (.inr (.inr (.inr rfl))) (ending (.inr rfl) there)
  | handleEnd _ there =>
    obtain rfl := named rfl
    exact .counts (.inr (.inr (.inl rfl))) (ending (.inl rfl) there)
  | life owes found live =>
    obtain rfl := named rfl
    exact .over rfl ⟨_, x, rfl, look, .life owes found live⟩

end MemberObjects
end Kernel
