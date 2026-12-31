module

public import Whitefoot.ConcurrencyProof.Invariants
public import Whitefoot.ConcurrencyProof.MemberObjects

/-!
# How an object stands for two steps beside each other (#1958)

Of a taken member's step and a step outside the member, one follows the other
with only the cleanup its own strand owes between them (`InTurn`). Each access
to an object's state and each use of an object is judged at the machine of the
first step (`Stands`): the object has no record there, or a handle, or none
left. Where both steps touch one object they find it alike (`meet`), and they
cannot both create it, nor both clean it up (`InTurn.over_over`). So they
access one state only within an atomic statement whose block started members
above both (`heldSiblings`), whose permission excludes a write
(`InTurn.states`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for part L12's simulation.
-/

@[expose] public section


namespace Kernel
namespace MemberStands

open Lineage HeldLive StrandTrace StrandOrder MemberBeside MemberObjects MemberCleanup

variable {C P : Type} [Code C P] {c : C} {env : Env} {u m n m₁ m₂ : Machine P}
  {src src' : StepSource} {s t v w : StrandId} {x y : Strand P} {o : ObjId}

/-! ## The strand that holds an object -/

/-- An object a strand that has not completed reaches is held by a strand it
is under. -/
theorem holderUnder (reach : Reaches c env (Machine.start c) u) : ∀ (n : Nat) (st : Strand P),
    st.id.length < n → st ∈ u.strands → st.completed = false → ∀ o ∈ st.reach.holding,
      ∃ h ∈ u.strands, o ∈ h.holding ∧ Under u h.id st.id
  | 0, _, short => by omega
  | n + 1, st, short => by
    intro mem active o held
    unfold Strand.reach at held
    split at held
    · cases member : st.member with
      | false =>
        rw [show st.within = [] from (Invariants.Tree.reached reach st mem).1 member] at held
        cases held
      | true =>
        obtain ⟨p, link⟩ := (Invariants.Tree.reached reach st mem).2 member active
        have id : p.id = st.starter := foundId link.look
        have shorter := link.shorter
        have through : o ∈ p.reach.holding := link.within ▸ held
        obtain ⟨h, hh, own, under⟩ := holderUnder reach n p (by rw [id]; omega)
          (List.mem_of_find?_eq_some link.look) link.active o through
        rw [id] at under
        exact ⟨h, hh, own, .member (strand?_of_nodup (strandIds_nodup reach) mem) member under⟩
    · exact ⟨st, mem, held, .self⟩

/-- Of two strands that reach one object, one strand holds it and both are
under that one. -/
theorem commonHolder (atomic : AtomicExclusive) (reach : Reaches c env (Machine.start c) u)
    (look : u.strand? s = some x) (look' : u.strand? t = some y) (active : x.completed = false)
    (active' : y.completed = false) (holds : o ∈ x.reach.holding) (holds' : o ∈ y.reach.holding) :
    ∃ h ∈ u.strands, o ∈ h.holding ∧ Under u h.id s ∧ Under u h.id t := by
  obtain ⟨h, hh, own, under⟩ := holderUnder reach _ x (Nat.lt_succ_self _) (List.mem_of_find?_eq_some look)
    active o holds
  obtain ⟨h', hh', own', under'⟩ := holderUnder reach _ y (Nat.lt_succ_self _)
    (List.mem_of_find?_eq_some look') active' o holds'
  have one : h.id = h'.id := Classical.byContradiction fun ne =>
    (atomic C P c env u o h h' reach hh hh').1 ne own own'
  rw [foundId look] at under
  rw [foundId look', ← one] at under'
  exact ⟨h, hh, own, under, under'⟩

/-- Two separated strands that reach one object are at or below two siblings
at a taken site. -/
theorem heldSiblings (reach : Reaches c env (Machine.start c) u) (sides : Sides u s t) {h : StrandId}
    (under : Under u h s) (under' : Under u h t) : ∃ w v, Siblings u w v ∧ w <+: s ∧ v <+: t := by
  have log := logged reach
  rcases sides.apart with ⟨x, _, context, sep⟩ | siblings
  · exact absurd ⟨fun p => chain (under.above log context p) (under'.pre log),
      fun p => chain (under'.above log context p) (under.pre log)⟩ sep
  · exact siblings

/-! ## What an execution keeps of an object -/

/-- An execution's machine, with what its handles are counted by. -/
structure Good (c : C) (env : Env) (u : Machine P) : Prop where
  reach : Reaches c env (Machine.start c) u
  counted : HandlesCountedIn u
  all : All u

theorem deadAlong (reach : Reaches c env (Machine.start c) u) (path : Reaches c env u n) :
    OtherStep.DeadStays u n := by
  induction path with
  | refl => exact fun _ b found dead => ⟨b, found, dead⟩
  | step a b d src first _ ih =>
    intro o ob found dead
    obtain ⟨ob', found', dead'⟩ := OtherStep.deadStays_step reach first o ob found dead
    exact ih (reach.tail first) o ob' found' dead'

theorem zeroStep (reach : Reaches c env (Machine.start c) u) (step : stepAt c env u src = some n)
    (zero : OtherStep.Zero u o) : OtherStep.Zero n o := by
  obtain ⟨ob, found, empty⟩ := zero
  have life := ((inv reach).step step).life o
  rw [found] at life
  cases later : n.obj? o with
  | none =>
    rw [later] at life
    exact (show False from life).elim
  | some ob' =>
    rw [later] at life
    exact ⟨ob', later, life.2.1 empty⟩

theorem zeroAlong (reach : Reaches c env (Machine.start c) u) (path : Reaches c env u n) :
    OtherStep.Zero u o → OtherStep.Zero n o := by
  induction path with
  | refl => exact id
  | step a b d src first _ ih => exact fun zero => ih (reach.tail first) (zeroStep reach first zero)

/-- A strand that owes the end of life of an object ends it in its step. -/
theorem lifeStep (step : stepAt c env u (.strand s) = some n) (look : u.strand? s = some x) {r : Option Place}
    {rest : List Pending} (owes : x.pending = .endOfLife o r :: rest) :
    ∃ ob, n.obj? o = some ob ∧ ob.live = false := by
  obtain ⟨b, es, raw⟩ := stepBy_next (step : stepBy c env u s = some n)
  rw [ReplaySteps.commitOf step raw]
  obtain ⟨hend, ⟨x₁, look₁, active⟩, room⟩ := stepStrand_next_shape raw
  cases Option.some.inj (look.symm.trans look₁)
  rw [stepStrand_pending hend look active room owes] at raw
  simp only [pendingStep] at raw
  split at raw <;> try contradiction
  rename_i u₁ more done
  cases raw
  show ∃ ob, u₁.obj? o = some ob ∧ ob.live = false
  unfold Kernel.endOfLife at done
  split at done <;> try contradiction
  rename_i ob found
  split at done <;> try contradiction
  dsimp only at done
  have dead : ((u.setObj o { ob with live := false }).emit x.id [.endOfLife o r.isSome]).obj? o =
      some { ob with live := false } := by
    rw [obj?_emit, obj?_setObj_self, found]
    rfl
  cases r with
  | none =>
    dsimp only at done
    split at done <;> try contradiction
    cases done
    exact ⟨{ ob with live := false }, dead, rfl⟩
  | some r =>
    dsimp only at done
    split at done <;> try contradiction
    split at done <;> try contradiction
    split at done <;> try contradiction
    cases done
    refine ⟨{ ob with live := false }, ?_, rfl⟩
    rw [obj?_emit]
    exact dead

theorem endHandles_store : ∀ {os : List ObjId} {u n : Machine P} {ps : List Pending},
    endHandles u s os = .ok (n, ps) → n.store = u.store
  | [], _, _, _, ok => by
    cases ok
    rfl
  | i :: os, u, n, ps, ok => by
    rw [endHandles] at ok
    split at ok <;> try contradiction
    rename_i u₁ p first
    split at ok <;> try contradiction
    rename_i u₂ q rest
    cases ok
    rw [endHandles_store rest]
    simp only [endHandle] at first
    split at first <;> try contradiction
    split at first <;> try contradiction
    split at first <;>
      · cases first
        rw [Machine.emit_store]
        rfl

/-- A strand that owes the release of a whole root finds a value there and
leaves none. -/
theorem releaseStep (step : stepAt c env u (.strand s) = some n) (look : u.strand? s = some x) {r : Root}
    {walk : Owned → List ObjId} {rest : List Pending} (owes : x.pending = .release ⟨r, []⟩ walk :: rest) :
    u.store.root? r ≠ none ∧ n.store.root? r = none := by
  obtain ⟨b, es, raw⟩ := stepBy_next (step : stepBy c env u s = some n)
  rw [ReplaySteps.commitOf step raw]
  obtain ⟨hend, ⟨x₁, look₁, active⟩, room⟩ := stepStrand_next_shape raw
  cases Option.some.inj (look.symm.trans look₁)
  rw [stepStrand_pending hend look active room owes] at raw
  simp only [pendingStep] at raw
  split at raw <;> try contradiction
  rename_i u₁ more done
  cases raw
  show u.store.root? r ≠ none ∧ u₁.store.root? r = none
  unfold Kernel.release at done
  split at done <;> try contradiction
  rename_i held store get put
  have get : u.store.root? r = some held := get
  have put : some (u.store.setRoot r none) = some store := put
  have gone : store.root? r = none := by
    rw [← Option.some.inj put]
    exact Store.root?_setRoot_self _ _ _
  refine ⟨by rw [get]; simp, ?_⟩
  dsimp only at done
  cases held with
  | ref =>
    try dsimp only at done
    cases done
    rw [Machine.emit_store]
    exact gone
  | range =>
    try dsimp only at done
    cases done
    rw [Machine.emit_store]
    exact gone
  | owned v =>
    try dsimp only at done
    rw [endHandles_store done]
    split
    · rw [Machine.emit_store]
      exact gone
    · rw [Machine.emit_store, Machine.emit_store]
      exact gone

/-! ## An object at the machine of the first step -/

/-- How object `o` stands at `m` for a step of strand `s` beside one of `t`:
it has no record, and `F` holds; the strand reaches it; the strand waits for
its guard on it while no third strand holds it; or it has no handle, and `O`
holds. -/
inductive Stands (m : Machine P) (s t : StrandId) (o : ObjId) (F O : Prop) : Prop
  | fresh (absent : m.obj? o = none) (f : F)
  | held {x : Strand P} (look : m.strand? s = some x) (active : x.completed = false)
      (holds : o ∈ x.reach.holding)
  | test {x : Strand P} {t' : ObjId} {h : Atomic} {seen : List (Held × Nat)} {next : P} (look : m.strand? s = some x)
      (mode : x.mode = .atomic t' h seen next) (named : o ∈ h.held t') (alone : ∀ z ∈ m.strands, z.id ≠ s → z.id ≠ t → o ∉ z.holding)
  | owed (zero : OtherStep.Zero m o) (own : O)

/-- How an object stands that two steps beside each other both touch. -/
inductive Meet (m : Machine P) (s t : StrandId) (o : ObjId) (F O F' O' : Prop) : Prop
  | fresh (absent : m.obj? o = none) (f : F) (f' : F')
  | held {x y : Strand P} (counted : HeldLive.Counted m o) (look : m.strand? s = some x)
      (look' : m.strand? t = some y) (active : x.completed = false) (active' : y.completed = false)
      (holds : o ∈ x.reach.holding) (holds' : o ∈ y.reach.holding)
  | owed (zero : OtherStep.Zero m o) (own : O) (own' : O')

variable {F O F' O' : Prop}

theorem Meet.symm (h : Meet m s t o F O F' O') : Meet m t s o F' O' F O := by
  cases h with
  | fresh absent f f' => exact .fresh absent f' f
  | held counted look look' active active' holds holds' =>
    exact .held counted look' look active' active holds' holds
  | owed zero own own' => exact .owed zero own' own

/-- A strand that is in no atomic statement of its own. -/
def Quiet (m : Machine P) (s : StrandId) : Prop :=
  ∀ x, m.strand? s = some x → x.holding = [] ∧ ∀ o h seen next, x.mode ≠ .atomic o h seen next

theorem Good.reached (good : Good c env m) (look : m.strand? s = some x) (active : x.completed = false)
    (holds : o ∈ x.reach.holding) : HeldLive.Counted m o :=
  reach_counted good.reach good.counted good.all (List.mem_of_find?_eq_some look) active holds

theorem Good.holds (good : Good c env m) (look : m.strand? s = some x) (holds : HeldLive.Holds x o) : HeldLive.Counted m o :=
  have mem := List.mem_of_find?_eq_some look
  heldCounted good.counted (good.all x mem o holds) mem holds

theorem counted_there (h : HeldLive.Counted m o) : m.obj? o ≠ none := by
  obtain ⟨ob, found, _⟩ := h
  rw [found]
  simp

theorem zero_there (h : OtherStep.Zero m o) : m.obj? o ≠ none := by
  obtain ⟨ob, found, _⟩ := h
  rw [found]
  simp

theorem begun_holds {t : ObjId} {h : Atomic} {seen : List (Held × Nat)} {next : P}
    (mode : x.mode = .atomic t h seen next) (named : o ∈ h.held t) :
    HeldLive.Holds x o := .inr (by rw [mode]; exact List.contains_iff_mem.mpr named)

/-- What both of two separated strands touch, one of which is in no atomic
statement of its own, stands alike for them. -/
theorem meet (good : Good c env m) (sides : Sides m s t) (quiet : Quiet m s)
    (h : Stands m s t o F O) (h' : Stands m t s o F' O') : Meet m s t o F O F' O' := by
  cases h with
  | test look mode => exact absurd mode ((quiet _ look).2 _ _ _ _)
  | fresh absent f =>
    cases h' with
    | fresh _ f' => exact .fresh absent f f'
    | held look active holds => exact absurd absent (counted_there (good.reached look active holds))
    | test look mode named => exact absurd absent (counted_there (good.holds look (begun_holds mode named)))
    | owed zero => exact absurd absent (zero_there zero)
  | owed zero own =>
    cases h' with
    | fresh absent => exact absurd absent (zero_there zero)
    | held look active holds => exact absurd zero (not_zero (good.reached look active holds))
    | test look mode named => exact absurd zero (not_zero (good.holds look (begun_holds mode named)))
    | owed _ own' => exact .owed zero own own'
  | held look active holds =>
    have counted := good.reached look active holds
    cases h' with
    | fresh absent => exact absurd absent (counted_there counted)
    | owed zero => exact absurd zero (not_zero counted)
    | held look' active' holds' => exact .held counted look look' active active' holds holds'
    | test _ _ _ alone =>
      obtain ⟨z, hz, own, under⟩ := holderUnder good.reach _ _ (Nat.lt_succ_self _)
        (List.mem_of_find?_eq_some look) active o holds
      rw [foundId look] at under
      refine absurd own (alone z hz (fun eq => sides.up (eq ▸ under)) fun eq => ?_)
      have found := strand?_of_nodup (strandIds_nodup good.reach) hz
      rw [eq] at found
      rw [(quiet z found).1] at own
      cases own

/-- How the state of an object a step from `m` accesses stands there. -/
theorem earlier (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some m₁)
    (live : src ≠ .terminate) {a : Access} (use : StateUse m m₁ src o a) :
    Stands m src.concerns t o (m₁.obj? o ≠ none) (Owing m src o) := by
  cases use with
  | made absent there => exact .fresh absent there
  | held look holds =>
    obtain ⟨_, _, mv⟩ := moves reach step live
    exact .held look (mv.adds.active _ _ rfl look) holds
  | test look mode named _ alone => exact .test look mode named fun z hz ne _ => alone z hz ne
  | over owes _ =>
    have zero : OtherStep.Zero m o := by
      obtain ⟨s, x, _, look, over⟩ := owes
      exact over.zero reach (List.mem_of_find?_eq_some look)
    exact .owed zero owes

/-! ## Two steps in turn -/

/-- A step of one strand from `m` to `m₁`, cleanup of the strand of a second
one from `m₁` to `n`, and that one's step from `n` to `m₂`, where the two are
separated at `m`. -/
structure InTurn (c : C) (env : Env) (m m₁ n m₂ : Machine P) (src src' : StepSource) : Prop where
  first : stepAt c env.unordered m src = some m₁
  own : m.sourceCleans src = false
  live : src ≠ .terminate
  path : CleanupReaches c env (· = src'.concerns) m₁ n
  second : stepAt c env.unordered n src' = some m₂
  live' : src' ≠ .terminate
  own' : n.sourceCleans src' = false
  sides : Sides m src.concerns src'.concerns
  ne : src.concerns ≠ src'.concerns
  good : ∀ u : Machine P, Reaches c env.unordered (Machine.start c) u → Good c env.unordered u
  handles : HandlesFaithful (P := P) c env.unordered
  start : Reaches c env.unordered (Machine.start c) m

namespace InTurn

variable (T : InTurn c env m m₁ n m₂ src src')
include T

theorem reach₁ : Reaches c env.unordered (Machine.start c) m₁ := T.start.tail T.first

theorem between : Reaches c env.unordered m n := .step _ _ _ _ T.first T.path.reaches

theorem reachN : Reaches c env.unordered (Machine.start c) n := reaches_append T.start T.between

theorem reach₂ : Reaches c env.unordered (Machine.start c) m₂ := T.reachN.tail T.second

/-- The strand of the second step has its record of `m` after the first step,
and one that differs by the cleanup alone before its own. -/
theorem record (look : n.strand? src'.concerns = some y) :
    Rest m₁ n ∧ ∃ y', m.strand? src'.concerns = some y' ∧ After m₁ y' y ∧ y'.completed = false ∧
      y.completed = false := by
  obtain ⟨y', look'⟩ := T.sides.right
  obtain ⟨_, _, mv⟩ := moves T.start T.first T.live
  obtain ⟨_, _, mv'⟩ := moves T.reachN T.second T.live'
  obtain ⟨rest, z, lookz, after⟩ := cleanupRests T.handles T.path T.reach₁
    (mv.adds.kept _ _ (Ne.symm T.ne) look')
  cases Option.some.inj (look.symm.trans lookz)
  have active := mv'.adds.active _ _ rfl look
  exact ⟨rest, y', look', after, by rw [← after.completed]; exact active, active⟩

/-- A third strand keeps its record. -/
theorem others (ne : w ≠ src.concerns) (ne' : w ≠ src'.concerns) (look : m.strand? w = some x) :
    n.strand? w = some x ∧ m₂.strand? w = some x := by
  obtain ⟨_, _, mv⟩ := moves T.start T.first T.live
  obtain ⟨_, _, mv'⟩ := moves T.reachN T.second T.live'
  have mid := cleanupSpares T.path T.reach₁ ne' (mv.adds.kept _ _ ne look)
  exact ⟨mid, mv'.adds.kept _ _ ne' mid⟩

/-- What the second step cleans up next is no frozen or one-word object. -/
theorem notClean (look : n.strand? t = some y) (eq : src' = .strand t) {p : Pending} {rest : List Pending}
    (owes : y.pending = p :: rest) : n.cleanupEntry p = false := by
  subst eq
  obtain ⟨_, _, mv'⟩ := moves T.reachN T.second T.live'
  have active := mv'.adds.active _ _ rfl look
  have own := T.own'
  simpa [Machine.sourceCleans, Machine.cleansNext, look, active, owes] using own

/-- An object whose cleanup is the second step had no handle before the
first. -/
theorem owing_zero (owing : Owing n src' o) : OtherStep.Zero m o := by
  obtain ⟨t, y, eq, look, over⟩ := owing
  have here : n.strand? src'.concerns = some y := by rw [eq]; exact look
  obtain ⟨rest, y', look', after, active', active⟩ := T.record here
  have mem := List.mem_of_find?_eq_some look'
  have zeroN := over.zero T.reachN (List.mem_of_find?_eq_some look)
  cases over with
  | life owes found live =>
    rcases after.owes _ (by rw [owes]; exact List.mem_cons_self) with old | clean
    · exact (inv T.start).owes y' mem _ old
    · have other := T.notClean look eq owes
      have clean : m₁.unshared o = true := clean
      have other : n.unshared o = false := other
      rw [rest.unshared, clean] at other
      cases other
  | release owes found dead =>
    rcases after.owes _ (by rw [owes]; exact List.mem_cons_self) with old | ⟨i, clean | clean⟩
    · rcases (inv T.start).owes y' mem _ old with ⟨i, b, found', _, zero, eq'⟩ | ⟨_, adm⟩
      · have root : Root.state o = b.kind.root i := congrArg Place.root eq'
        have same : o = i := by
          cases k : b.kind <;> simp [k, ObjKind.root] at root
          exact root
        exact ⟨b, by rw [same]; exact found', zero⟩
      · have held : o ∈ y'.reach.holding :=
          ChildWrites.writeHolding_sub (StepUses.admitted_state adm (o := o) rfl)
        rw [← after.reach] at held
        exact absurd zeroN (not_zero ((T.good n T.reachN).reached here active held))
    · cases clean
    · cases clean

/-- The two steps do not both clean up one object. -/
theorem over_over (h : Owing m src o) (h' : Owing n src' o) : False := by
  have zero := T.owing_zero h'
  obtain ⟨s, x, eq, look, over⟩ := h
  obtain ⟨t, y, eq', look', over'⟩ := h'
  have first := T.first
  have second := T.second
  rw [eq] at first
  rw [eq'] at second
  cases over' with
  | life _ found' live' =>
    have dead : ∃ ob, n.obj? o = some ob ∧ ob.live = false := by
      cases over with
      | life owes =>
        obtain ⟨ob, found, dead⟩ := lifeStep first look owes
        exact deadAlong T.reach₁ T.path.reaches o ob found dead
      | release _ found dead => exact deadAlong T.start T.between o _ found dead
    obtain ⟨ob, found, dead⟩ := dead
    cases Option.some.inj (found.symm.trans found')
    rw [live'] at dead
    cases dead
  | release owes' found' dead' =>
    have here : n.strand? src'.concerns = some y := by rw [eq']; exact look'
    obtain ⟨rest, y', lookm, after, active', _⟩ := T.record here
    cases over with
    | release owes =>
      have gone := (releaseStep first look owes).2
      rw [← rest.store (.state o) (fun _ h => nomatch h) (fun _ h => nomatch h)] at gone
      exact (releaseStep second look' owes').1 gone
    | life owes found live =>
      rcases after.owes _ (by rw [owes']; exact List.mem_cons_self) with old | ⟨i, clean | clean⟩
      · rcases (inv T.start).owes y' (List.mem_of_find?_eq_some lookm) _ old with
          ⟨i, b, foundb, dead, _, place⟩ | ⟨_, adm⟩
        · have root : Root.state o = b.kind.root i := congrArg Place.root place
          have same : o = i := by
            cases k : b.kind <;> simp [k, ObjKind.root] at root
            exact root
          subst same
          cases Option.some.inj (found.symm.trans foundb)
          rw [live] at dead
          cases dead
        · have held : o ∈ y'.reach.holding :=
            ChildWrites.writeHolding_sub (StepUses.admitted_state adm (o := o) rfl)
          exact not_zero ((T.good m T.start).reached lookm active' held) zero
      · cases clean
      · cases clean

/-- How the state of an object the second step accesses stands at `m`. -/
theorem later {a : Access} (use : StateUse n m₂ src' o a) :
    Stands m src'.concerns src.concerns o (n.obj? o = none) (Owing n src' o) := by
  cases use with
  | made absent there =>
    refine .fresh (Classical.byContradiction fun found => ?_) absent
    exact HandlePlaces.stays T.start T.between found absent
  | held look holds =>
    obtain ⟨_, y', look', after, active, _⟩ := T.record look
    exact .held look' active (by rw [← after.reach]; exact holds)
  | test look mode named _ alone =>
    obtain ⟨_, y', look', after, _, _⟩ := T.record look
    refine .test look' (by rw [← after.mode]; exact mode) named fun z hz ne ne' => ?_
    have found := (T.others ne' ne (strand?_of_nodup (strandIds_nodup T.start) hz)).1
    exact alone z (List.mem_of_find?_eq_some found) ne
  | over owes _ => exact .owed (T.owing_zero owes) owes

/-- An object that a strand above both holds lives after the two steps. -/
theorem lives {h : Strand P} (mem : h ∈ m.strands) (holds : o ∈ h.holding)
    (under : Under m h.id src.concerns) (under' : Under m h.id src'.concerns) :
    ∃ ob, m₂.obj? o = some ob ∧ ob.live = true := by
  have found := strand?_of_nodup (strandIds_nodup T.start) mem
  have later := (T.others (fun eq => T.sides.down (eq ▸ under')) (fun eq => T.sides.up (eq ▸ under)) found).2
  exact (T.good m₂ T.reach₂).all h (List.mem_of_find?_eq_some later) o (.inl holds)

section
variable {Q : Type} {J : Judges Q} {V : Views Q} {den : Denotes Q} {R : CellDomain}

/-- The two steps access the state of one object only to read. -/
theorem states (atomic : AtomicExclusive) (facts : MemberFacts c env.unordered J V den R m₂)
    (receives : ∀ u : Machine P, Reaches c env.unordered (Machine.start c) u → Receives u)
    (quiet : Quiet m src.concerns ∨ Quiet m src'.concerns) {e e' : Event} (he : e ∈ stepEvents m m₁)
    (he' : e' ∈ stepEvents n m₂) {a a' : Access} (kind : e.kind = .access a) (kind' : e'.kind = .access a')
    (root : a.place.root = .state o) (root' : a'.place.root = .state o) (over : a.overlaps a' = true) :
    a.writes = false ∧ a'.writes = false := by
  have before := earlier (t := src'.concerns) T.start T.first T.live
    (stateUse T.start T.first (receives m T.start) he kind root)
  have after := T.later (stateUse T.reachN T.second (receives n T.reachN) he' kind' root')
  have good := T.good m T.start
  have met : Meet m src.concerns src'.concerns o (m₁.obj? o ≠ none) (Owing m src o)
      (n.obj? o = none) (Owing n src' o) := by
    rcases quiet with q | q
    · exact meet good T.sides q before after
    · exact (meet good T.sides.symm q after before).symm
  cases met with
  | fresh _ there gone => exact absurd gone (HandlePlaces.stays T.reach₁ T.path.reaches there)
  | owed _ own own' => exact (T.over_over own own').elim
  | held _ look look' active active' holds holds' =>
    obtain ⟨h, hh, own, under, under'⟩ := commonHolder atomic T.start look look' active active' holds holds'
    obtain ⟨w, v, siblings, pre, pre'⟩ := heldSiblings T.start T.sides under under'
    obtain ⟨ob, found, live⟩ := T.lives hh own under under'
    have still {b : Access} (at' : b.place.root = .state o) : m₂.cleanupObject? b.place = none := by
      simp [Machine.cleanupObject?, at', found, live]
    have keep := keepsStep T.reachN T.second T.live'
    have keeps := (keepsStep T.start T.first T.live).trans ((keepsCleanup T.path T.reach₁).trans keep)
    have log := logged T.start
    obtain ⟨i, hi⟩ : ∃ i : Nat, m₂.trace[i]? = some e := by
      obtain ⟨i, hi⟩ := List.getElem?_of_mem
        (((keepsCleanup T.path T.reach₁).trans keep).trace.subset (List.mem_of_mem_drop he))
      exact ⟨i, by rw [← Array.getElem?_toList]; exact hi⟩
    obtain ⟨j, hj⟩ : ∃ j : Nat, m₂.trace[j]? = some e' := by
      obtain ⟨j, hj⟩ := List.getElem?_of_mem (List.mem_of_mem_drop he')
      exact ⟨j, by rw [← Array.getElem?_toList]; exact hj⟩
    obtain ⟨k, k', hk, hk', rest⟩ := siblings
    rcases StepEvents.source T.first he with ⟨es, eo, x, hx⟩ | ⟨_, v, other⟩
    · rcases StepEvents.source T.second he' with ⟨es', eo', y, hy⟩ | ⟨_, v, other⟩
      · exact siblingsApart facts hi hj (by rw [es, es']; exact T.ne)
          ⟨k, k', keeps.members _ hk, keeps.members _ hk', rest⟩
          (chain pre (by rw [eo]; exact (ownerOf T.start hx).under))
          (chain pre' (by rw [eo']; exact (ownerOf T.reachN hy).under)) kind kind'
          (noRelease hi kind (still root)) (noRelease hj kind' (still root')) over (by rw [root]; rfl)
      · rw [kind'] at other
        cases other
    · rw [kind] at other
      cases other

end

end InTurn

end MemberStands
end Kernel
