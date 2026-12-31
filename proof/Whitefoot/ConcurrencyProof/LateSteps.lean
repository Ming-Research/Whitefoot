module

public import Whitefoot.ConcurrencyLemmas
public import Whitefoot.OpenOrders
public import Whitefoot.ConcurrencyProof.Invariants
public import Whitefoot.ConcurrencyProof.JoinChildWalk
public import Whitefoot.ConcurrencyProof.MemberBirths
public import Whitefoot.ConcurrencyProof.MemberRestrict
public import Whitefoot.ConcurrencyProof.MembersNeverWait
public import Whitefoot.ConcurrencyProof.ReplayOwed
public import Whitefoot.ConcurrencyProof.StepOrders
public import Whitefoot.ConcurrencyProof.StorePut
public import Whitefoot.ConcurrencyProof.StrandOrigins

/-!
# Block M2c of part L12's proofs (#1871)

Proves `LateStepsLeave`, piece 3: the late steps of a rearrangement change
nothing the three simulation statements compare. It takes no open statement as
a premise.

A late step is one of a taken member's strand (`lateStep`), since a late
origin lies below a member and no context lies between them (`memberAbove`).
Such a strand holds no object itself, takes no waiting step and does not end
the execution. The one case split over its step (`memberStep`) finds that it
writes the state of an object in three cases only: the statement it runs under
holds the object, its origin creates it, or it releases the state of an object
one of whose handles a strand below it ended (`owing`). `UntouchedLate`
excludes each. The step that ends the execution changes no strand and runs at
most a row, whose accesses its strand's holding admits (`endState`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel

/-! ## Interleavings and alike events -/

theorem Merge.left_only {α : Type} : ∀ l : List α, Merge l [] l
  | [] => .nil
  | a :: l => .left a (left_only l)

theorem Merge.right_only {α : Type} : ∀ r : List α, Merge [] r r
  | [] => .nil
  | b :: r => .right b (right_only r)

/-- The right list goes on after the end. -/
theorem Merge.more {α : Type} {l r out : List α} (h : Merge l r out) (b : List α) :
    Merge l (r ++ b) (out ++ b) := by
  induction h with
  | nil => exact right_only b
  | left a _ ih => exact .left a ih
  | right a _ ih => exact .right a ih

/-- The left list goes on after the end. -/
theorem Merge.moreLeft {α : Type} {l r out : List α} (h : Merge l r out) (b : List α) :
    Merge (l ++ b) r (out ++ b) := by
  induction h with
  | nil => exact left_only b
  | left a _ ih => exact .left a ih
  | right a _ ih => exact .right a ih

/-- Alike lists of events hold the same host events. -/
theorem EventsAlike.hosts {l l' : List Event} (h : EventsAlike l l') :
    l.filter Event.host = l'.filter Event.host := by
  have key : ∀ e e' : Event, e.clear.shape = e'.clear.shape → e.clear.key = e'.clear.key :=
    fun _ _ h => congrArg Prod.fst h
  have host : ∀ e : Event, e.clear.key.host = e.host := fun e => e.clear.host_key.trans e.host_clear
  have out : ∀ e : Event, e.host = true → e.clear.key = e := fun e he => by
    rw [Event.key_of_host (e.host_clear.trans he)]
    obtain ⟨_, k, _, _⟩ := e
    cases k <;> first | rfl | cases he
  have window : ∀ e : Event, e.kind.records = true → e.host = false := fun e he => by
    obtain ⟨_, k, _, _⟩ := e
    cases k <;> first | rfl | cases he
  induction h using EventsAlike.induct with
  | empty => rfl
  | left some_ ih => rw [List.filter_cons_of_neg (by simp [window _ some_]), ih]
  | right some_ ih => rw [List.filter_cons_of_neg (by simp [window _ some_]), ih]
  | @both e e' l l' _ _ _ shape _ ih =>
    have same : e.host = e'.host := by rw [← host e, key e e' shape, host e']
    cases he : e.host with
    | false => rw [List.filter_cons_of_neg (by simp [he]), List.filter_cons_of_neg (by simp [← same, he]), ih]
    | true =>
      have he' : e'.host = true := same ▸ he
      have eq : e = e' := (out e he).symm.trans ((key e e' shape).trans (out e' he'))
      rw [List.filter_cons_of_pos he, List.filter_cons_of_pos he', ih, eq]

namespace LateSteps

open Lineage (Growth Present Taken)

variable {C P Q : Type} {m n u v w : Machine P} {s z : StrandId} {x t y : Strand P} {o : ObjId}

/-! ## The state of an object no strand holds, over a row -/

/-- A write admitted under holdings without `o` keeps `o`'s state. -/
theorem putKeeps {r : StrandReach} (free : o ∉ r.holding) {a : Access} {st st' : Store} {h : Option Held}
    (ok : a.defined st r.writeHolding = true) (put : st.put a.place h = some st') :
    st'.get? ⟨.state o, []⟩ = st.get? ⟨.state o, []⟩ := by
  refine StorePut.putOther put fun e => free (ChildWrites.writeHolding_sub ?_)
  exact ChildWalk.held_admitted (ChildWrites.defined_admitted ok) (Eq.symm e)

/-- A row keeps the state of an object its strand's step does not hold. -/
theorem rowKeeps {r : StrandReach} (free : o ∉ r.holding) (row : Row P) {st st' : Store}
    {acc evs : List RowEvent} {ctl : Control P} (h : execRow r row st acc = .ok st' evs ctl) :
    st'.get? ⟨.state o, []⟩ = st.get? ⟨.state o, []⟩ := by
  induction row generalizing st acc with
  | read p k ih =>
    simp only [execRow] at h
    split at h
    · exact ih _ h
    · cases h
  | consume p k mark ih =>
    simp only [execRow] at h
    split at h
    · rename_i _ _ hd _ hp
      exact (ih _ h).trans (putKeeps free hd hp)
    · cases h
  | write p v next ih =>
    simp only [execRow] at h
    split at h
    · rename_i _ hd hp
      exact (ih h).trans (putKeeps free hd hp)
    · cases h
  | claim p u k ih =>
    simp only [execRow] at h
    split at h
    · rename_i _ hd _
      split at h
      · exact ih _ h
      · split at h
        · rename_i _ hp
          exact (ih _ h).trans (putKeeps free hd hp)
        · cases h
    · cases h
  | outside => cases h
  | finish => cases h; rfl

/-! ## What a join appends -/

section Join

variable {R : EvKind → Prop} {r : StrandReach} {acts : List ActId}
  (idle : ∀ k, (∀ a, k = .access a → a.writes = false) → R k)
  (own : ∀ p, ({ kind := .write, place := p } : Access).admitted r.writeHolding = true →
    R (.access { kind := .write, place := p }))

include idle

theorem readKind (p : Place) : R (.access { kind := .read, place := p }) := by
  refine idle _ fun a e => ?_
  cases e
  simp [Access.writes]

theorem stillKind {k : EvKind} (h : ReplaySides.Still k) : R k :=
  idle k fun a e => absurd e (h.access a)

include own

theorem reduceAdds {cl : CellPart} (h : reduceCell m s r acts cl = .ok n) :
    ReplaySides.Adds R m n := by
  have reads : ∀ k ∈ acts.map (fun a => EvKind.access { kind := .read, place := cl.copy a }), R k := by
    intro k hk
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hk
    exact readKind idle _
  have still : ∀ k, ReplaySides.Still k → R k := fun _ q => stillKind idle q
  unfold reduceCell at h
  dsimp only at h
  split at h
  · split at h <;> try contradiction
    split at h <;> try contradiction
    refine ReplaySides.Adds.write ((ReplaySides.Adds.refl m).emit ?_) h still (own _)
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact readKind idle _
    · exact reads k hk
  · split at h
    · exact ReplaySides.Adds.write ((ReplaySides.Adds.refl m).emit reads) h still (own _)
    · cases h
      exact (ReplaySides.Adds.refl m).emit reads

theorem reducesAdds {i : Nat} {cells : List Cell} (h : reduceCells m s r acts i cells = .ok n) :
    ReplaySides.Adds R m n :=
  reduceCells_keeps (R := ReplaySides.Adds R m) h
    (fun ks reads => (ReplaySides.Adds.refl m).emit fun k hk => by
      obtain ⟨_, _, _, rfl⟩ := reads k hk
      exact readKind idle _)
    (fun _ _ _ _ g first => g.trans (reduceAdds idle own first))

theorem resultsAdds {ids : List StrandId} (h : joinResults m s r ids = .ok n) :
    ReplaySides.Adds R m n := by
  induction ids generalizing m with
  | nil =>
    rw [joinResults] at h
    cases h
    exact .refl _
  | cons i ids ih =>
    rw [joinResults] at h
    split at h
    · split at h
      · split at h
        · rename_i written
          exact ((ReplaySides.Adds.refl m).write written (fun _ q => stillKind idle q) (own _)).trans (ih h)
        · cases h
      · cases h
      · exact ih h
    · exact ih h

end Join

/-! ## What a member's strand owes -/

/-- A strand below `s` has ended a handle of `o`. -/
def Did (u : Machine P) (s : StrandId) (o : ObjId) : Prop :=
  ∃ e ∈ u.trace.toList, e.kind = .handleEnd o ∧ s <+: e.origin

/-- What a member's strand owes: the release of the state of an object its
step holds or a handle of which a strand below it ended, or the end of life of
such an object. -/
def Owes (u : Machine P) (t : Strand P) : Pending → Prop
  | .release p _ => ∀ o, p.root = .state o → o ∈ t.reach.holding ∨ Did u t.id o
  | .endOfLife o r => r = none ∧ Did u t.id o
  | .drop _ => True

theorem Did.later (h : Did u s o) (pre : u.trace.toList <+: v.trace.toList) : Did v s o := by
  obtain ⟨e, he, rest⟩ := h
  exact ⟨e, pre.subset he, rest⟩

theorem Owes.move {q : Pending} (h : Owes u x q) (pre : u.trace.toList <+: v.trace.toList)
    (id : y.id = x.id) (reach : y.reach = x.reach) : Owes v y q := by
  cases q with
  | release p walk =>
    intro o root
    rw [id, reach]
    exact (h o root).imp_right fun d => d.later pre
  | endOfLife o r =>
    refine ⟨h.1, ?_⟩
    rw [id]
    exact h.2.later pre
  | drop _ => trivial

/-- An event of a step of strand `s`, whose record is `x`: one that writes an
object's state writes one the step holds, one its origin creates, or a shared
object's a handle of which a strand below `s` ended. -/
def Writes (u : Machine P) (x : Strand P) (s : StrandId) (k : EvKind) : Prop :=
  ∀ a o, k = .access a → a.writes = true → a.place.root = .state o →
    o ∈ x.reach.holding ∨ o.1 = u.originOf s ∨
      (Did u s o ∧ ∃ b, u.obj? o = some b ∧ b.kind = .shared)

theorem stateRoot {k : ObjKind} {i : ObjId} (h : k.root i = .state o) : k = .shared ∧ i = o := by
  cases k with
  | shared => exact ⟨rfl, by simpa [ObjKind.root] using h⟩
  | frozen => simp [ObjKind.root] at h
  | word => simp [ObjKind.root] at h

section Reached

variable [Code C P] {c : C} {E : Env} {J : Judges Q} {T : CellDomain} {src : StepSource}

theorem prefixStep (reach : Reaches c E (Machine.start c) u) (step : stepAt c E u src = some v) :
    u.trace.toList <+: v.trace.toList :=
  (FrameStep.stepAt_rel (FrameStep.inv_reaches reach (FrameStep.inv_start c)) step).trace

theorem goingBefore (step : stepAt c E u src = some v) : u.ended = none := by
  cases h : u.ended with
  | none => rfl
  | some _ =>
    rw [endedTakesNoStep C P c E u src (by simp [h])] at step
    cases step

/-- An object keeps its kind. -/
theorem kindKept (reach : Reaches c E (Machine.start c) u) (path : Reaches c E u v) {b : Obj}
    (hb : u.obj? o = some b) : ∃ b', v.obj? o = some b' ∧ b'.kind = b.kind := by
  induction path generalizing b with
  | refl => exact ⟨b, hb, rfl⟩
  | step a d z src run _ ih =>
    have life := (OtherStep.Inv.step (OtherStep.Inv.path reach (OtherStep.Inv.start c)) run).life o
    rw [hb] at life
    cases hd : d.obj? o with
    | none =>
      rw [hd] at life
      exact False.elim life
    | some b₁ =>
      rw [hd] at life
      obtain ⟨b', hb', same⟩ := ih (reach.tail run) hd
      exact ⟨b', hb', same.trans life.1⟩

theorem growStep (reach : Reaches c E (Machine.start c) u) (step : stepAt c E u src = some v) :
    Growth u v := by
  have inv := FrameStep.inv_reaches reach (FrameStep.inv_start c)
  have rel := FrameStep.stepAt_rel inv step
  by_cases live : src = .terminate
  · subst live
    have was := HeldLive.terminateStrands step
    exact ⟨fun y => (rel.grow y).1, fun y => (rel.grow y).2,
      fun t ⟨z, hz⟩ => ⟨z, (StrandOrigins.strand?_same was t).trans hz⟩,
      fun t _ ⟨z, hz⟩ => ⟨z, (StrandOrigins.strand?_same was t).symm.trans hz⟩⟩
  · obtain ⟨x, X, look, mv⟩ := (StrandOrigins.moved inv (StrandOrigins.everyone reach) step).resolve_left live
    exact mv.growth rel look

theorem grow (reach : Reaches c E (Machine.start c) u) (path : Reaches c E u v) : Growth u v := by
  induction path with
  | refl => exact ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ h => h, fun _ _ h => h⟩
  | step a d z src run _ ih =>
    have g := growStep reach run
    have h := ih (reach.tail run)
    exact ⟨fun y => Nat.le_trans (g.numbers y) (h.numbers y),
      fun y => Nat.le_trans (g.started y) (h.started y),
      fun y p => h.present y (g.present y p),
      fun y r p => g.old y r (h.old y (g.reserved r) p)⟩

/-! ## The members of a machine that has not ended -/

theorem preserves (all : ChoiceFaithful (P := P) c E J T) (reach : Reaches c E (Machine.start c) w)
    (live : w.ended = none) : Lineage.Preserves c E w := by
  obtain ⟨⟨V, den, facts⟩, _⟩ := all E w (.refl E) reach
  apply Lineage.preservesOfRows facts.faithful.stayLocal live
  intro u v t turn mode pending run
  exact turn.row facts.faithful.stayLocal facts.faithful.sites facts.permitted
    (Lineage.controls c E live) mode pending run

theorem memberState (all : ChoiceFaithful (P := P) c E J T) (reach : Reaches c E (Machine.start c) w)
    (live : w.ended = none) : Lineage.State c E w w :=
  (preserves all reach live).state ⟨reach, .refl w⟩

theorem neverWaits (all : ChoiceFaithful (P := P) c E J T) (reach : Reaches c E (Machine.start c) w)
    (s : StrandId) : ¬ MemberWaits c w s := by
  obtain ⟨⟨V, den, facts⟩, _⟩ := all E w (.refl E) reach
  exact membersNeverWait C P Q c E J V den w facts.permitted reach facts.faithful.sites
    facts.faithful.stayLocal s

/-- The strand whose running origin lies below a member of a later machine is
a member below it: no context lies between them. -/
theorem memberAbove (all : ChoiceFaithful (P := P) c E J T) (reach : Reaches c E (Machine.start c) u)
    (path : Reaches c E u w) (live : w.ended = none) (look : u.strand? s = some x)
    (found : w.strand? z = some t) (mem : t.member = true) (pre : z <+: u.originOf s) :
    x.member = true ∧ z <+: s := by
  have steps := preserves all (Lineage.append reach path) live
  have before := steps.state ⟨reach, path⟩
  have span := (steps.interval reach before path (.refl w)).2
  have owner := (before.get look).owner
  have id := Lineage.foundId look
  rw [ChildWrites.found_origin look] at pre
  have here : Present u z := (grow reach path).old z (owner.used.above pre) ⟨t, found⟩
  obtain ⟨y, hy⟩ := here
  obtain ⟨t', ht', same⟩ := span.strand z y hy
  obtain rfl : t' = t := Option.some.inj (ht'.symm.trans found)
  have member : y.member = true := same.member.symm.trans mem
  have under : z <+: x.id := owner.longest z ⟨y, hy⟩ pre
  refine ⟨?_, by rw [← id]; exact under⟩
  cases plain : x.member with
  | true => rfl
  | false =>
    obtain ⟨y', hy', context⟩ := before.contexts x (Lineage.lookupSelf look) plain z ⟨y, hy⟩ under
    obtain rfl : y' = y := Option.some.inj (hy'.symm.trans hy)
    rw [member] at context
    cases context

/-- The root strand is no member. -/
theorem rootPlain (all : ChoiceFaithful (P := P) c E J T) (reach : Reaches c E (Machine.start c) u)
    (live : u.ended = none) : ∃ x, u.strand? [] = some x ∧ x.member = false := by
  have span := ((preserves all reach live).interval (.refl _) (Lineage.initial c E u) reach (.refl u)).2
  obtain ⟨x, look, same⟩ := span.strand []
    { id := [], frames :=
      [{ point := Code.entry c, act := (Code.entryStart (P := P) c).act, origin := [] }] } rfl
  exact ⟨x, look, same.member⟩

/-- The host produces for no member. -/
theorem hostPlain (all : ChoiceFaithful (P := P) c E J T) (reach : Reaches c E (Machine.start c) u)
    (step : stepAt c E u (.host s) = some v) (look : u.strand? s = some x) : x.member = false := by
  have sound := (memberState all reach (goingBefore step)).get look
  simp only [stepAt] at step
  split at step
  · unfold produceStep at step
    split at step <;> try contradiction
    rename_i x' look'
    obtain rfl : x' = x := Option.some.inj (look'.symm.trans look)
    split at step <;> try contradiction
    rename_i k dest writes next mode
    exact (sound.host _ _ _ _ _ mode).2.2.2
  · cases step

/-! ## The step of a member -/

/-- An end of life that the release of a value queues is of an object whose
handle the step ended. -/
theorem queuedEnd (reach : Reaches c E (Machine.start c) u) {b : Machine P} {es : List Effect}
    (raw : stepStrand c E u x.id = .next b es) (step : stepBy c E u x.id = some (commit b es))
    (look : u.strand? x.id = some x) (under : x.id <+: x.origin) {p : Place}
    {walk : Owned → List ObjId} {rest : List Pending} (owes : x.pending = .release p walk :: rest)
    (found : b.strand? x.id = some y) (mem : Pending.endOfLife o none ∈ y.pending) :
    Pending.endOfLife o none ∈ rest ∨ Did b x.id o := by
  obtain ⟨going, ⟨x', look', active⟩, room⟩ := stepStrand_next_shape raw
  obtain rfl : x' = x := Option.some.inj (look'.symm.trans look)
  have run := raw
  rw [stepStrand_pending going look active room owes] at run
  simp only [pendingStep] at run
  split at run
  · rename_i n qs rel
    obtain ⟨held, store, mid, got, _, _, _, _, _, _, ended, _⟩ := ReplayOwed.released rel
    cases run
    rw [ChildEvents.strand?_setStrand rfl found] at mem
    rcases List.mem_append.mp mem with new | old
    · right
      obtain ⟨i, hi, e⟩ := ended.queued _ new
      cases e
      have count := StepOrders.handleEnds reach raw o
      simp only [got] at count
      cases held with
      | owned value =>
        have pos : 0 < ((walk value).map Effect.handleEnd).count (.handleEnd o) :=
          List.count_pos_iff.mpr (List.mem_map_of_mem hi)
        rw [← count] at pos
        obtain ⟨e, he, ke⟩ := List.countP_pos_iff.mp pos
        have at' := (StepOrders.orderedOrigins (s := .strand x'.id) reach step (by simp) he
          (x := .handleEnd o) (by simp) ke).2
        have origin : e.origin = x'.origin := at'.trans (ChildWrites.found_origin look)
        exact ⟨e, List.mem_of_mem_drop he, eq_of_beq ke, by rw [origin]; exact under⟩
      | ref _ => cases hi
      | range _ _ => cases hi
    · exact .inl old
  · cases run

/-- The one case split over a member's step: what it writes of objects' state,
and what it leaves its strand owing. -/
theorem memberStep (all : ChoiceFaithful (P := P) c E J T) (reach : Reaches c E (Machine.start c) u)
    (step : stepBy c E u s = some v) (look : u.strand? s = some x) (mem : x.member = true)
    (owes : ∀ q ∈ x.pending, Owes u x q) :
    ReplaySides.Adds (Writes u x s) u v ∧ ∀ y, v.strand? s = some y → ∀ q ∈ y.pending, Owes v y q := by
  obtain ⟨b, es, raw⟩ := stepBy_next step
  have eq := ReplaySteps.commitOf step raw
  subst eq
  obtain ⟨going, ⟨x', look', active⟩, room⟩ := stepStrand_next_shape raw
  obtain rfl : x' = x := Option.some.inj (look'.symm.trans look)
  have id : x'.id = s := Lineage.foundId look
  subst id
  have sound := (memberState all reach going).get look
  have empty : x'.holding = [] := sound.empty mem
  have record := (FrameStep.inv_reaches reach (FrameStep.inv_start c)).record
  have inside : x' ∈ u.strands := List.mem_of_find?_eq_some look
  have pre : u.trace.toList <+: b.trace.toList :=
    show u.trace.toList <+: (commit b es).trace.toList from
      prefixStep (src := .strand x'.id) reach step
  have silent : ∀ k, (∀ a, k = .access a → a.writes = false) → Writes u x' x'.id k := by
    intro k h a o e writes
    rw [h a e] at writes
    cases writes
  have still : ∀ k, ReplaySides.Still k → Writes u x' x'.id k := fun _ h => stillKind silent h
  have good : ∀ {a : Access}, a.admitted x'.writes = true → Writes u x' x'.id (.access a) := by
    intro a adm a' o e _ root
    cases e
    exact .inl (ChildWrites.writeHolding_sub (ChildWalk.held_admitted adm root))
  suffices both : ReplaySides.Adds (Writes u x' x'.id) u b ∧
      ∀ y, b.strand? x'.id = some y → ∀ q ∈ y.pending, Owes b y q from
    ⟨both.1.same rfl, fun y found q hq => (both.2 y found q hq).move (List.prefix_refl _) rfl rfl⟩
  cases hp : x'.pending with
  | cons p rest =>
    have run := raw
    rw [stepStrand_pending going look active room hp] at run
    have tail : ∀ q ∈ rest, Owes u x' q := fun q hq => owes q (by rw [hp]; exact List.mem_cons_of_mem _ hq)
    have head := owes p (by rw [hp]; exact List.mem_cons_self)
    have owed := (OtherStep.Inv.path reach (OtherStep.Inv.start c)).owes x' inside p
      (by rw [hp]; exact List.mem_cons_self)
    have noRecv : ∀ o r, p = Pending.endOfLife o r → r = none := by
      rintro o r rfl
      exact head.1
    rcases ChildEvents.pendingRun record noRecv run with
      ⟨p, walk, n, qs, l, out, tr, each, ends⟩ | ⟨o, n, ob, walk, out, tr, _, _, _⟩ |
      ⟨act, n, done, out, adds⟩
    · refine ⟨⟨_, by rw [out]; exact tr, fun e he => ?_⟩, fun y found q hq => ?_⟩
      · rcases List.mem_cons.mp he with rfl | he
        · intro a o ke _ root
          cases ke
          rcases owed with ⟨i, ob, hob, _, _, place⟩ | ⟨_, adm⟩
          · have root' : ob.kind.root i = .state o := by rw [← root, place]
            obtain ⟨kind, rfl⟩ := stateRoot root'
            exact (head i root).imp_right fun d => .inr ⟨d, ob, hob, kind⟩
          · exact .inl (ChildWrites.writeHolding_sub (ChildWalk.held_admitted adm root))
        · exact silent _ fun a ke => absurd ke (each e he a)
      · have found' := found
        rw [out] at found'
        have same := ChildEvents.strand?_setStrand rfl found'
        have hq' : q ∈ qs ++ rest := by rw [same] at hq; exact hq
        rcases List.mem_append.mp hq' with new | old
        · obtain ⟨o, rfl⟩ := ends q new
          refine ⟨rfl, ?_⟩
          rcases queuedEnd reach raw step look sound.owner.under hp found hq with old | did
          · have d := (tail _ old).2.later pre
            rw [same]
            exact d
          · rw [same]
            exact did
        · refine (tail q old).move pre ?_ ?_ <;> rw [same] <;> rfl
    · refine ⟨⟨_, by rw [out]; exact tr, fun e he => ?_⟩, fun y found q hq => ?_⟩
      · obtain rfl := List.mem_singleton.mp he
        exact silent _ fun a ke => by cases ke
      · rw [out] at found
        have same := ChildEvents.strand?_setStrand rfl found
        have hq' : q ∈ Pending.release ⟨ob.kind.root o, []⟩ walk :: rest := by rw [same] at hq; exact hq
        rcases List.mem_cons.mp hq' with rfl | old
        · intro o' root
          obtain ⟨_, rfl⟩ := stateRoot root
          right
          have d := head.2.later pre
          rw [same]
          exact d
        · refine (tail q old).move pre ?_ ?_ <;> rw [same] <;> rfl
    · refine ⟨?_, fun y found q hq => ?_⟩
      · rw [out]
        exact (adds.mono fun k h => silent k fun a ke => absurd ke (h a)).set _
      · rw [out] at found
        have same := ChildEvents.strand?_setStrand rfl found
        have hq' : q ∈ rest := by rw [same] at hq; exact hq
        refine (tail q hq').move pre ?_ ?_ <;> rw [same] <;> rfl
  | nil =>
    cases hm : x'.mode with
    | host k dest writes next produced =>
      have plain := (sound.host _ _ _ _ _ hm).2.2.2
      rw [mem] at plain
      cases plain
    | atomic k hd seen next =>
      have plain := (sound.atomic _ _ _ _ hm).1
      rw [mem] at plain
      cases plain
    | joining ids cells next =>
      refine ⟨?_, fun y found q hq => ?_⟩
      · have run := raw
        simp only [stepStrand, going, look, active, room, hp, hm, Bool.false_eq_true, ↓reduceIte] at run
        split at run
        · cases run
        split at run
        · rename_i m₃ h₃
          split at run
          · rename_i m₄ h₄
            cases run
            have joins : ReplaySides.Adds (Writes u x' x'.id) u (u.emit x'.id (ids.map EvKind.join)) := by
              refine (ReplaySides.Adds.refl u).emit fun k hk => ?_
              obtain ⟨i, _, rfl⟩ := List.mem_map.mp hk
              exact silent _ fun a ke => by cases ke
            have reduced := joins.trans (reducesAdds silent (fun _ adm => good adm) h₃)
            have results := reduced.trans (resultsAdds silent (fun _ adm => good adm) h₄)
            refine ReplaySides.Adds.set (ReplaySides.Adds.same (results.emit fun k hk => ?_) (by rfl)) _
            obtain ⟨act, _, ha⟩ := List.mem_flatMap.mp hk
            exact still k (ReplaySides.activationEnd_still _ _ k ha)
          · cases run
        · cases run
      · have set := ReplaySteps.joining_strands going look active room hp hm raw
        have here := ReplaySteps.found look (by rw [StepWalk.goto_id]) set
        obtain rfl := Option.some.inj (here.symm.trans found)
        rw [StepWalk.goto_pending] at hq
        have hq' : q ∈ x'.pending := hq
        rw [hp] at hq'
        cases hq'
    | run =>
      have run := raw
      rw [stepStrand_row going look active room hp hm] at run
      obtain ⟨f, fs, store, evs, ctl, frames, row, control⟩ := ChildEvents.rowSplit run
      have calm : ctl.waits = false := by
        cases waits : ctl.waits with
        | false => rfl
        | true =>
          exact (neverWaits all reach x'.id
            ⟨going, x', f, fs, store, evs, ctl, look, mem, active, hm, hp, frames, row, waits⟩).elim
      generalize rowStamp c _ _ _ _ _ _ = stamp at control
      generalize windowBoundary c _ _ _ _ _ _ = boundary at control
      have first : ReplaySides.Adds (Writes u x' x'.id) u (u.afterStampedRow x'.id store evs stamp) := by
        rw [Machine.afterStampedRow_eq]
        refine ReplaySides.Adds.claims (ReplaySides.Adds.emit
          (ReplaySides.Adds.store (ReplaySides.Adds.refl u) store) ?_) _
        intro k hk
        intro a' o e _ root
        subst e
        obtain ⟨a, inRow, rfl⟩ := stamp.mem.mp hk
        have ok := ChildWalk.rowGoodFrom _ row (fun _ hb => by simp [RowEvent.accesses] at hb) a inRow
        exact .inl (ok.2 o root)
      have origin : u.originOf x'.id = f.origin := by
        rw [ChildWrites.found_origin look]
        simp [Strand.origin, frames]
      by_cases ending : ∃ next, ctl = .atomicEnd next
      · obtain ⟨next, rfl⟩ := ending
        simp only [applyControl] at control
        split at control
        · rename_i n pend done
          have done' : completeStatement (u.afterStampedRow x'.id store evs stamp) x'.id [] = .ok (n, pend) := by
            rw [← empty]
            exact done
          simp only [completeStatement, Except.ok.injEq, Prod.mk.injEq] at done'
          obtain ⟨rfl, rfl⟩ := done'
          cases control
          refine ⟨first.set _, fun y found q hq => ?_⟩
          rw [ChildEvents.strand?_setStrand rfl found] at hq
          have hq' : q ∈ x'.pending := hq
          rw [hp] at hq'
          cases hq'
        · cases control
      · have notEnd : ∀ next, ctl ≠ .atomicEnd next := fun next e => ending ⟨next, e⟩
        refine ⟨first.trans ((ReplaySides.controlEvents calm notEnd control).mono fun k made => ?_),
          fun y found q hq => ?_⟩
        · rcases made with quiet | ⟨a, rfl, acc⟩
          · exact still k quiet
          · cases acc with
            | reached p adm => exact good adm
            | created kind =>
              intro a o e _ root
              cases e
              obtain ⟨_, rfl⟩ := stateRoot root
              exact .inr (.inl origin.symm)
            | discarded alone =>
              have alone' : x'.member = false := alone
              rw [mem] at alone'
              cases alone'
        · rcases ChildEvents.controlOwes
              (st := windowStrand { x' with steps := x'.steps + 1 } fs ctl boundary) calm notEnd hp
              control y found with old | new
          · have old' : u.strand? x'.id = some y :=
              (ChildWrites.strand?_of (ReplaySteps.stamped_strands _ _ _ _ _) _).symm.trans old
            obtain rfl := Option.some.inj (old'.symm.trans look)
            rw [hp] at hq
            cases hq
          · cases new.owed q hq with
            | release p walk adm =>
              intro o root
              left
              rw [new.reach]
              exact ChildWrites.writeHolding_sub (ChildWalk.held_admitted adm root)
            | drop _ => trivial
            | discarded alone =>
              have alone' : x'.member = false := alone
              rw [mem] at alone'
              cases alone'

/-- At every machine an execution reaches, a member's strand owes only what
`Owes` admits. -/
theorem owing (all : ChoiceFaithful (P := P) c E J T) (reach : Reaches c E (Machine.start c) u) :
    ∀ t y, u.strand? t = some y → y.member = true → ∀ q ∈ y.pending, Owes u y q := by
  refine reaches_invariant (c := c) (env := E)
    (fun u : Machine P => ∀ t y, u.strand? t = some y → y.member = true → ∀ q ∈ y.pending, Owes u y q)
    ?_ ?_ reach
  · intro t y hy _ q hq
    have inside : y ∈ (Machine.start c : Machine P).strands := List.mem_of_find?_eq_some hy
    have eq : y = { id := [], frames :=
        [{ point := Code.entry c, act := (Code.entryStart (P := P) c).act, origin := [] }] } :=
      List.mem_singleton.mp inside
    subst eq
    cases hq
  · intro u v src reach ih step t y hy mem q hq
    have inv := FrameStep.inv_reaches reach (FrameStep.inv_start c)
    have pre := prefixStep reach step
    by_cases live : src = .terminate
    · subst live
      have old := (StrandOrigins.strand?_same (HeldLive.terminateStrands step) t).symm.trans hy
      exact (ih t y old mem q hq).move pre rfl rfl
    · obtain ⟨x, X, look, mv⟩ :=
        (StrandOrigins.moved inv (StrandOrigins.everyone reach) step).resolve_left live
      by_cases e : t = src.concerns
      · subst e
        have member : x.member = true := by
          rcases HeldLive.stepRecords step with ⟨x', X', lookOld, _, here, follows, _⟩ | same
          · obtain rfl : x' = x := Option.some.inj (lookOld.symm.trans look)
            obtain rfl : X' = y := Option.some.inj (here.symm.trans hy)
            exact follows.same.member.symm.trans mem
          · have old := (StrandOrigins.strand?_same same _).symm.trans hy
            obtain rfl : x = y := Option.some.inj (look.symm.trans old)
            exact mem
        cases src with
        | terminate => exact absurd rfl live
        | host s =>
          have plain := hostPlain all reach step look
          rw [member] at plain
          cases plain
        | strand s => exact (memberStep all reach step look member (ih s x look member)).2 y hy q hq
      · rcases mv.others t y e hy with old | ⟨begun, _⟩
        · exact (ih t y old mem q hq).move pre rfl rfl
        · rw [begun.pending] at hq
          cases hq

/-- A member's step leaves the state of an object it neither holds, creates
nor cleans up. -/
theorem stateKept (all : ChoiceFaithful (P := P) c E J T) (reach : Reaches c E (Machine.start c) u)
    (step : stepAt c E u (.strand s) = some v) (look : u.strand? s = some x) (mem : x.member = true)
    (o : ObjId) : v.store.root? (.state o) = u.store.root? (.state o) ∨ o ∈ x.reach.holding ∨
      o.1 = u.originOf s ∨ (Did u s o ∧ ∃ b, u.obj? o = some b ∧ b.kind = .shared) := by
  by_cases same : v.store.get? ⟨.state o, []⟩ = u.store.get? ⟨.state o, []⟩
  · exact .inl same
  · right
    rcases frameWrites C P c E u v (.strand s) ⟨.state o, []⟩ reach step same with
      ⟨e, he, a, ke, writes, over⟩ | ⟨act, name, root, _⟩
    · obtain ⟨l, tr, each⟩ := (memberStep all reach step look mem (owing all reach s x look mem)).1
      rw [StepCounts.stepEvents_append tr] at he
      refine each e he a o ke writes ?_
      unfold Place.overlaps at over
      rcases Bool.or_eq_true_iff.mp over with h | h
      · exact (ov_covers_iff.mp h).1.symm
      · exact (ov_covers_iff.mp h).1
    · cases root

/-- A member's step that does not end the execution leaves which objects are
held. -/
theorem holdingKept (all : ChoiceFaithful (P := P) c E J T) (reach : Reaches c E (Machine.start c) u)
    (step : stepAt c E u (.strand s) = some v) (look : u.strand? s = some x) (mem : x.member = true)
    (live : v.ended = none) (o : ObjId) :
    (∃ st ∈ v.strands, o ∈ st.holding) ↔ ∃ st ∈ u.strands, o ∈ st.holding := by
  rcases HeldLive.stepRecords step with ⟨x', X, look', _, here, follows, each⟩ | same
  · obtain rfl : x' = x := Option.some.inj (look'.symm.trans look)
    have was : x'.holding = [] := ((memberState all reach (goingBefore step)).get look).empty mem
    have now : X.holding = [] :=
      ((memberState all (reach.tail step) live).get here).empty (follows.same.member.trans mem)
    constructor
    · rintro ⟨st, hs, ho⟩
      rcases each st hs with old | rfl | born
      · exact ⟨st, old, ho⟩
      · rw [now] at ho
        cases ho
      · rw [born.holding] at ho
        cases ho
    · rintro ⟨st, hs, ho⟩
      have found := strand?_of_nodup (strandIds_nodup reach) hs
      have other : st.id ≠ s := by
        intro e
        rw [e] at found
        obtain rfl := Option.some.inj (found.symm.trans look)
        rw [was] at ho
        cases ho
      have kept : v.strand? st.id = some st := by
        refine Classical.byContradiction fun ne => ?_
        have gone := ((frameRecords C P c E u v (.strand s) reach step).1 st.id other
          (by rw [found]; exact ne)).1
        rw [found] at gone
        cases gone
      exact ⟨st, List.mem_of_find?_eq_some kept, ho⟩
  · rw [same]

/-! ## Late steps -/

/-- An execution's machine that has not ended and has every member of a taken
site of `m` as a member's strand. -/
structure Known (c : C) (E : Env) (m w : Machine P) : Prop where
  reached : Reaches c E (Machine.start c) w
  going : w.ended = none
  taken : ∀ z k, Taken m z k → ∃ t, w.strand? z = some t ∧ t.member = true

/-- A late origin lies below a taken member, and every origin below it is
late. -/
theorem lateMember {p : StrandId} (late : AfterIncomplete m p) :
    ∃ z k, z <+: p ∧ Taken m z k ∧ ∀ y, z <+: y → AfterIncomplete m y := by
  obtain ⟨k, ⟨z, pre, mem⟩, taken, rest⟩ := late
  exact ⟨z, k, pre, ⟨mem, taken⟩, fun y below => ⟨k, ⟨z, below, mem⟩, taken, rest⟩⟩

/-- A late step is of a member's strand below a late member, and does not end
the execution. -/
theorem lateStep (all : ChoiceFaithful (P := P) c E J T) (known : Known c E m w)
    (reach : Reaches c E (Machine.start c) u) (path : Reaches c E u w)
    (late : AfterIncomplete m (u.originOf src.concerns)) (step : stepAt c E u src = some v) :
    ∃ s x z, src = .strand s ∧ u.strand? s = some x ∧ x.member = true ∧ x.completed = false ∧
      z <+: s ∧ (∀ y, z <+: y → AfterIncomplete m y) ∧ v.ended = none := by
  have going := goingBefore step
  obtain ⟨z, k, pre, taken, spread⟩ := lateMember late
  obtain ⟨t, found, member⟩ := known.taken z k taken
  obtain ⟨r, atRoot, plain⟩ := rootPlain all reach going
  have notRoot : src.concerns ≠ [] := by
    intro e
    rw [e] at pre
    have h := (memberAbove all reach path known.going atRoot found member pre).1
    rw [plain] at h
    cases h
  cases src with
  | terminate => exact absurd rfl notRoot
  | host s =>
    have there : ∃ x, u.strand? s = some x := by
      have run := step
      simp only [stepAt] at run
      split at run
      · unfold produceStep at run
        split at run <;> try contradiction
        rename_i x look
        exact ⟨x, look⟩
      · cases run
    obtain ⟨x, look⟩ := there
    have h := (memberAbove all reach path known.going look found member pre).1
    rw [hostPlain all reach step look] at h
    cases h
  | strand s =>
    obtain ⟨b, es, raw⟩ := stepBy_next step
    obtain ⟨_, ⟨x, look, active⟩, _⟩ := stepStrand_next_shape raw
    obtain ⟨mem, under⟩ := memberAbove all reach path known.going look found member pre
    refine ⟨s, x, z, rfl, look, mem, active, under, spread, Classical.byContradiction fun ended => ?_⟩
    rcases endsOnlyByItsSource C P c E u v (.strand s) step going ended with bad |
      ⟨s', fs, ctl, eq, ⟨st, f, store, evs, look', pending, mode, frames, row⟩, how⟩
    · cases bad
    · cases eq
      rcases how with ⟨root, _⟩ | ⟨fn, args, status, dest, rfl⟩
      · exact notRoot root
      · obtain rfl : st = x := Option.some.inj (look'.symm.trans look)
        exact neverWaits all reach s
          ⟨going, st, f, fs, store, evs, _, look, mem, active, mode, pending, frames, row, rfl⟩

theorem latePath (late : LateReaches c E m u v) : Reaches c E u v := by
  induction late with
  | refl => exact .refl _
  | step a d z src _ run _ ih => exact .step a d z src run ih

/-- The late steps are none, or the last of them is a step from the machine
the others lead to. -/
theorem lateLast (late : LateReaches c E m u v) :
    v = u ∨ ∃ (d : Machine P) (src : StepSource), Reaches c E u d ∧
      AfterIncomplete m (d.originOf src.concerns) ∧ stepAt c E d src = some v := by
  induction late with
  | refl => exact .inl rfl
  | step a d z src after run _ ih =>
    rcases ih with rfl | ⟨d', src', path, after', run'⟩
    · exact .inr ⟨a, src, .refl a, after, run⟩
    · exact .inr ⟨d', src', .step a d d' src run path, after', run'⟩

/-- What late steps from `u` to `w` leave. -/
structure Left (m u w : Machine P) : Prop where
  states : ∀ o, (∀ st ∈ w.strands, o ∉ st.holding) → ¬ AfterIncomplete m o.1 →
    (∀ e ∈ w.trace.toList, e.kind = .handleEnd o → (∃ b, w.obj? o = some b ∧ b.kind = .shared) →
      ¬ AfterIncomplete m e.origin) →
    w.store.root? (.state o) = u.store.root? (.state o)
  holding : ∀ o, (∃ st ∈ w.strands, o ∈ st.holding) ↔ ∃ st ∈ u.strands, o ∈ st.holding
  events : ∃ new, w.trace.toList = u.trace.toList ++ new ∧
    ∀ e ∈ new, e.host = true → AfterIncomplete m e.origin

theorem lateLeaves (all : ChoiceFaithful (P := P) c E J T) (late : LateReaches c E m u w)
    (reach : Reaches c E (Machine.start c) u) (known : Known c E m w) : Left m u w := by
  induction late with
  | refl => exact ⟨fun _ _ _ _ => rfl, fun _ => .rfl, [], (List.append_nil _).symm, fun _ h => by cases h⟩
  | step a d w src after run rest ih =>
    have onward := latePath rest
    have path : Reaches c E a w := .step a d w src run onward
    obtain ⟨s, x, z, rfl, look, mem, active, under, spread, going⟩ := lateStep all known reach path after run
    have left := ih (reach.tail run) known
    have holding : ∀ o, (∃ st ∈ w.strands, o ∈ st.holding) ↔ ∃ st ∈ a.strands, o ∈ st.holding :=
      fun o => (left.holding o).trans (holdingKept all reach run look mem going o)
    refine ⟨fun o free outside ends => ?_, holding, ?_⟩
    · rcases stateKept all reach run look mem o with same | bad
      · exact (left.states o free outside ends).trans same
      · exfalso
        rcases bad with held | born | ⟨⟨e, he, ke, below⟩, b, hb, shared⟩
        · obtain ⟨h, hh, own, _⟩ :=
            holderPrefixesMembers C P c E a reach x (List.mem_of_find?_eq_some look) active o held
          obtain ⟨st, hs, ho⟩ := (holding o).mpr ⟨h, hh, own⟩
          exact free st hs ho
        · apply outside
          rw [born]
          exact after
        · obtain ⟨b', hb', kind⟩ := kindKept reach path hb
          exact ends e ((prefix_of_reaches reach path).subset he) ke ⟨b', hb', kind.trans shared⟩
            (spread e.origin (under.trans below))
    · obtain ⟨new, tr, each⟩ := left.events
      obtain ⟨l, tr', _⟩ := (memberStep all reach run look mem (owing all reach s x look mem)).1
      refine ⟨l ++ new, by rw [tr, tr', List.append_assoc], fun e he host => ?_⟩
      rcases List.mem_append.mp he with now | later
      · have origin := (StepOrders.orderedOrigins reach run (by simp)
          (by rw [StepCounts.stepEvents_append tr']; exact now) (x := .host) (by simp) host).2
        rw [origin]
        exact after
      · exact each e later host

/-! ## The step that ends the execution -/

/-- The step that ends the execution keeps the state of an object no strand
holds. -/
theorem endState (reach : Reaches c E (Machine.start c) u) (step : stepAt c E u src = some v)
    (ended : v.ended ≠ none) (free : ∀ st ∈ u.strands, o ∉ st.holding) :
    v.store.root? (.state o) = u.store.root? (.state o) := by
  rcases (Invariants.endKeeps step (goingBefore step) ended).2 with
    same | ⟨st, f, fs, evs, ctl, _, run, look, _, _, _, row⟩
  · rw [same]
  · obtain ⟨b, es, raw⟩ := stepBy_next run
    obtain ⟨_, ⟨st', look', active⟩, _⟩ := stepStrand_next_shape raw
    obtain rfl : st' = st := Option.some.inj (look'.symm.trans look)
    refine rowKeeps (fun held => ?_) _ row
    obtain ⟨h, hh, own, _⟩ :=
      holderPrefixesMembers C P c E u reach st' (List.mem_of_find?_eq_some look) active o held
    exact free h hh own

/-- The step that ends the execution starts no member. -/
theorem endTaken (all : ChoiceFaithful (P := P) c E J T) (reach : Reaches c E (Machine.start c) u)
    (step : stepAt c E u src = some v) (ended : v.ended ≠ none) {k : MemberKey} (taken : Taken v z k) :
    ∃ t, u.strand? z = some t ∧ t.member = true := by
  have going := goingBefore step
  by_cases old : (z, k) ∈ u.members
  · exact (memberState all reach going).taken z k ⟨old, taken.2⟩
  · obtain ⟨t, found, member, _⟩ := Birth.bornFrame reach step taken.1 old taken.2
    exact ⟨t, (StrandOrigins.strand?_same (Invariants.endKeeps step going ended).1 z).symm.trans found, member⟩

end Reached

end LateSteps

open LateSteps

/-- The late steps of a rearrangement change nothing the simulation
statements compare. -/
theorem lateStepsLeave : LateStepsLeave := by
  intro C P Q _ c env J T m env' m₁ m₂ faithful re
  have within := re.reordering.within re.choice
  have quiet : NoExhaustion env := by
    obtain ⟨⟨_, _, h⟩, _⟩ := faithful.facts env (Machine.start c) (.refl env) (.refl _)
    exact h.inexhaustible
  have quiet' : NoExhaustion env' := by
    intro s n
    rw [within.exhaust]
    exact quiet s n
  have all : ChoiceFaithful (P := P) c env'.unordered J T :=
    faithful.facts.within ((Env.Within.unordered quiet').trans within)
  have serial : Reaches c env'.unordered (Machine.start c) m₁ := reaches_unordered re.serial.reaches
  have free : ∀ o, UntouchedLate m o → ∀ st ∈ m₂.strands, o ∉ st.holding := by
    intro o untouched st hs ho
    obtain ⟨t, ht, held⟩ := (re.holding o).mp ⟨st, hs, ho⟩
    exact untouched.1 t ht held
  have ends : ∀ o, UntouchedLate m o → ∀ e ∈ m₂.trace.toList, e.kind = .handleEnd o →
      (∃ b, m₂.obj? o = some b ∧ b.kind = .shared) → ¬ AfterIncomplete m e.origin := by
    intro o untouched e he ke shared late
    obtain ⟨e', he', ke', origin⟩ := re.handleEnds e he o ke shared
    refine untouched.2.2 e' he' (ke'.trans ke) ?_
    rw [origin]
    exact late
  rcases re.late with late | ⟨u₁, u₂, src, first, late, step₁, step₂, ended₁, same, alike⟩
  · have path := latePath late
    have reached := Lineage.append serial path
    cases going : m₂.ended with
    | none =>
      have known : Known c env'.unordered m m₂ :=
        ⟨reached, going, fun z k taken =>
          (memberState all reached going).taken z k ⟨re.members _ taken.1, taken.2⟩⟩
      have left := lateLeaves all late serial known
      obtain ⟨new, tr, each⟩ := left.events
      refine ⟨(Lineage.openOfReaches path going).symm,
        fun o untouched => left.states o (free o untouched) untouched.2.1 (ends o untouched),
        fun o => (left.holding o).symm, new.filter Event.host, fun e he => ?_, ?_⟩
      · obtain ⟨he, host⟩ := List.mem_filter.mp he
        exact each e he host
      · unfold history
        rw [tr, List.filter_append]
        exact (Merge.left_only _).more _
    | some value =>
      rcases lateLast late with rfl | ⟨d, src, before, after, step⟩
      · exact ⟨going.symm, fun _ _ => rfl, fun _ => .rfl, [], fun _ h => (by cases h), Merge.left_only _⟩
      · exfalso
        have reach := Lineage.append serial before
        have ended : m₂.ended ≠ none := by rw [going]; simp
        have known : Known c env'.unordered m d :=
          ⟨reach, goingBefore step, fun z k taken =>
            endTaken all reach step ended ⟨re.members _ taken.1, taken.2⟩⟩
        obtain ⟨_, _, _, _, _, _, _, _, _, live⟩ := lateStep all known reach (.refl d) after step
        exact ended live
  · have reach₁ : Reaches c env'.unordered (Machine.start c) u₁ := reaches_unordered first
    have open₁ := openOrdersAllowEveryStep C P c env' u₁ m₁ src step₁
    have reach₂ := Lineage.append reach₁ (latePath late)
    have done₁ : m₁.ended ≠ none := by
      intro e
      rw [e] at ended₁
      cases ended₁
    have done₂ : m₂.ended ≠ none := by rw [same]; exact done₁
    have known : Known c env'.unordered m u₂ :=
      ⟨reach₂, goingBefore step₂, fun z k taken =>
        endTaken all reach₂ step₂ done₂ ⟨re.members _ taken.1, taken.2⟩⟩
    have left := lateLeaves all late reach₁ known
    have strands₁ := (Invariants.endKeeps open₁ (goingBefore open₁) done₁).1
    have strands₂ := (Invariants.endKeeps step₂ (goingBefore step₂) done₂).1
    have pre₂ := prefixStep reach₂ step₂
    obtain ⟨new, tr, each⟩ := left.events
    refine ⟨same, fun o untouched => ?_, fun o => ?_, new.filter Event.host, fun e he => ?_, ?_⟩
    · have free₂ : ∀ st ∈ u₂.strands, o ∉ st.holding := by
        rw [← strands₂]
        exact free o untouched
      have free₁ : ∀ st ∈ u₁.strands, o ∉ st.holding := by
        intro st hs ho
        obtain ⟨t, ht, held⟩ := (left.holding o).mpr ⟨st, hs, ho⟩
        exact free₂ t ht held
      have middle := left.states o free₂ untouched.2.1 fun e he ke ⟨b, hb, shared⟩ => by
        obtain ⟨b', hb', kind⟩ := kindKept reach₂ (.step _ _ _ src step₂ (.refl m₂)) hb
        exact ends o untouched e (pre₂.subset he) ke ⟨b', hb', kind.trans shared⟩
      exact ((endState reach₂ step₂ done₂ free₂).trans middle).trans
        (endState reach₁ open₁ done₁ free₁).symm
    · rw [strands₁, strands₂]
      exact (left.holding o).symm
    · obtain ⟨he, host⟩ := List.mem_filter.mp he
      exact each e he host
    · obtain ⟨new₁, tr₁⟩ := prefixStep reach₁ open₁
      obtain ⟨new₂, tr₂⟩ := pre₂
      have hosts := alike.hosts
      rw [StepCounts.stepEvents_append tr₂.symm, StepCounts.stepEvents_append tr₁.symm] at hosts
      unfold history
      rw [← tr₂, ← tr₁, tr, List.filter_append, List.filter_append, List.filter_append, hosts]
      exact ((Merge.left_only _).more _).moreLeft _

end Kernel
