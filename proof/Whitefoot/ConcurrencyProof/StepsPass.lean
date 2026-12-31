module

public import Whitefoot.ConcurrencyProof.AdjacentRace
public import Whitefoot.ConcurrencyProof.ForeignNames
public import Whitefoot.ConcurrencyProof.HeldApart
public import Whitefoot.ConcurrencyProof.ReorderEvents
public import Whitefoot.ConcurrencyProof.StepAfter
public import Whitefoot.ConcurrencyProof.UseSources

/-!
# A step after another strand's does not depend on it (#779)

Two sources that concern different strands both have a step at `m`; the first
is taken, and then the second (`Pair`). Where the second is no point of an
atomic statement and the two have no two shared effects, none of the five
orders leads from an event of the first step to one of the second
(`Pair.unordered`). So in an execution without a race no accesses of the two
conflict (`Pair.apart`), and the second does not depend on the first
(`Pair.mayPass`):

- a claim of a word and a write of it that is no claim overlap, since the
  write is of the whole word (`UseSources.wordWhole`);
- neither step creates an object the other uses or ends its life, since the
  strand that uses the object finds a handle of it at `m`, where no place it
  reaches has been written by the other (`Pair.kept`), and an object whose end
  of life is owed has none;
- neither names a binding of an activation of the other's strand
  (`ForeignNames`), and a point's guard reads only what its events show
  (`GuardPoints`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel.StepsPass

open ForeignNames UseSources
open HandleRoom (Lives)
open Lineage (Present)

variable {C P : Type} [Code C P] {c : C} {env : Env} {m n p q : Machine P} {a b src : StepSource}
  {x y : Strand P} {e e' : Event} {o : ObjId} {v v' : Bool}

/-! ## Events -/

theorem names_access {z : Access} {r : Root} (kind : e.kind = .access z) (root : z.place.root = r) :
    e.names r := by
  unfold Event.names
  rw [kind]
  exact root

theorem overlap_symm {z z' : Access} (ov : z.overlaps z' = true) : z'.overlaps z = true := by
  simpa only [Access.overlaps, Place.overlaps, Bool.or_comm] using ov

theorem overlap_root {p q : Place} (ov : p.overlaps q = true) : p.root = q.root := by
  unfold Place.overlaps at ov
  rw [Bool.or_eq_true] at ov
  rcases ov with h | h
  · exact (ov_covers_iff.mp h).1.symm
  · exact (ov_covers_iff.mp h).1

/-- The strand of an event is the one its step concerns. -/
theorem strandOf (step : stepAt c env m src = some n) (live : src ≠ .terminate) (he : e ∈ stepEvents m n) :
    e.strand = src.concerns := by
  rcases StepEvents.after step with ⟨_, _, made⟩ | ⟨eq, _⟩
  · exact (made.log.events he).1
  · exact absurd eq live

/-- A step that tests a guard is a point. -/
theorem guardPoint (guards : GuardsNameNoWord c) (reach : Reaches c env (Machine.start c) m)
    (step : stepAt c env m src = some n) {g : GuardReads} (h : (stepLabelOf m n src).guard = some g) :
    ∃ o hd, GuardPoints.Point m n src.concerns o hd g.reads ∧ g.objects = hd.held o ∧ g.words = [] := by
  cases src with
  | host s => cases h
  | terminate => cases h
  | strand s =>
    have h : m.guardReads s = some g := h
    by_cases waits : GuardPoints.Waits m s
    · obtain ⟨x, o, hd, seen, next, look, mode⟩ := waits
      obtain ⟨reads, G⟩ := GuardPoints.point guards reach step look mode
      obtain rfl := Option.some.inj (h.symm.trans G.guard)
      exact ⟨o, hd, G, rfl, rfl⟩
    · rw [GuardPoints.reads_none waits] at h
      cases h

/-! ## Two steps in turn -/

/-- Sources `a` and `b`, of different strands, each have a step at `m`; `a`
takes its step to `p`. -/
structure Start (c : C) (env : Env) (a b : StepSource) (m p : Machine P) (x y : Strand P) : Prop where
  safe : SafeRuns c env
  values : StartArgsAreValues c
  guards : GuardsNameNoWord c
  premises : HandlePremises c env
  reach : Reaches c env.unordered (Machine.start c) m
  first : stepAt c env.unordered m a = some p
  here : ∃ w, stepAt c env.unordered m b = some w
  liveA : a ≠ .terminate
  liveB : b ≠ .terminate
  ne : a.concerns ≠ b.concerns
  still : p.ended = none
  plain : ¬ GuardPoints.Waits m b.concerns
  left : m.strand? a.concerns = some x
  right : m.strand? b.concerns = some y

/-- After the step of `a`, `b` takes one to `q`, and the two steps have no two
shared effects. -/
structure Pair (c : C) (env : Env) (a b : StepSource) (m p q : Machine P) (x y : Strand P) : Prop
    extends Start c env a b m p x y where
  second : stepAt c env.unordered p b = some q
  quiet : ∀ e ∈ stepEvents m p, ∀ e' ∈ stepEvents p q, e.shared = true → e'.shared = true → False

namespace Start

variable (T : Start c env a b m p x y)
include T

theorem reachP : Reaches c env.unordered (Machine.start c) p := T.reach.tail T.first

theorem two : Two c env.unordered m a.concerns b.concerns x y := by
  obtain ⟨w, hw⟩ := T.here
  have goingA : x.completed = false := by
    obtain ⟨_, _, mv⟩ := StrandTrace.moves T.reach T.first T.liveA
    exact mv.adds.active _ _ rfl T.left
  have goingB : y.completed = false := by
    obtain ⟨_, _, mv⟩ := StrandTrace.moves T.reach hw T.liveB
    exact mv.adds.active _ _ rfl T.right
  exact ⟨T.reach, T.premises.sourced m T.reach, T.ne,
    MemberBeside.separatedTogether T.reach T.first T.liveA hw T.liveB T.ne, T.left, T.right, goingA, goingB⟩

theorem same : p.strand? b.concerns = some y := StepAfter.sameRecord T.reach T.first T.right T.ne.symm

/-- The step of `a`. -/
theorem F : Stepping c env.unordered m a.concerns x a m p where
  reach := T.reach
  look := T.left
  joins := fun owes => joinsDone T.reach T.first T.liveA T.left owes
  keeps := .refl m
  reachU := T.reach
  same := rfl
  concerns := rfl
  step := T.first
  live := T.liveA
  rows := T.premises.sourced p T.reachP

/-- The step of `b` at `m`. -/
theorem beside {w : Machine P} (step : stepAt c env.unordered m b = some w) :
    Stepping c env.unordered m b.concerns y b m w where
  reach := T.reach
  look := T.right
  joins := fun owes => joinsDone T.reach step T.liveB T.right owes
  keeps := .refl m
  reachU := T.reach
  same := rfl
  concerns := rfl
  step := step
  live := T.liveB
  rows := T.premises.sourced w (T.reach.tail step)

/-- No event of the first step names a binding of the second's strand. -/
theorem foreignF (he : e ∈ stepEvents m p) {act : ActId} (mine : Mine m b.concerns act.1) (name : String) :
    ¬ e.names (.binding act name) :=
  T.F.foreign T.two.symm T.values he mine

end Start

namespace Pair

variable (T : Pair c env a b m p q x y)
include T

/-- The step of `b` after that of `a`. -/
theorem G : Stepping c env.unordered m b.concerns y b p q where
  reach := T.reach
  look := T.right
  joins := fun owes => by
    obtain ⟨w, hw⟩ := T.here
    exact joinsDone T.reach hw T.liveB T.right owes
  keeps := MemberBeside.keepsStep T.reach T.first T.liveA
  reachU := T.reachP
  same := T.same.trans T.right.symm
  concerns := rfl
  step := T.second
  live := T.liveB
  rows := T.premises.sourced q (T.reachP.tail T.second)

/-- No event of the second step names a binding of the first's strand. -/
theorem foreignG (he : e ∈ stepEvents p q) {act : ActId} (mine : Mine m a.concerns act.1) (name : String) :
    ¬ e.names (.binding act name) :=
  T.G.foreign T.two T.values he mine

/-! ### What the strands owe, hold and wait at -/

theorem memA : x ∈ m.strands := List.mem_of_find?_eq_some T.left

theorem memB : y ∈ m.strands := List.mem_of_find?_eq_some T.right

theorem apartIds : x.id ≠ y.id := by
  rw [StepWalk.found_id T.left, StepWalk.found_id T.right]
  exact T.ne

/-- The second step is no statement's effect. -/
theorem noEffect {point : Bool} (he : e ∈ stepEvents p q) : e.kind ≠ .atomicEffect o point := by
  intro kind
  obtain ⟨s, z, t, hd, seen, next, eq, look, mode, _⟩ := effects T.reachP T.second he kind
  have look : p.strand? b.concerns = some z := by
    rw [eq]
    exact look
  obtain rfl := Option.some.inj (T.same.symm.trans look)
  exact T.plain ⟨y, t, hd, seen, next, T.right, mode⟩

/-- Where the first step is a statement's point, the second's strand holds no
object the statement names. -/
theorem point {point : Bool} (he : e ∈ stepEvents m p) (kind : e.kind = .atomicEffect o point) :
    o ∉ y.holding := by
  obtain ⟨s, z, t, hd, seen, next, eq, look, mode, named⟩ := effects T.reach T.first he kind
  have first := T.first
  have ne := T.ne
  rw [eq] at first ne
  obtain ⟨reads, G⟩ := GuardPoints.point T.guards T.reach first look mode
  refine G.alone o named y T.memB ?_
  rw [StepWalk.found_id T.right]
  exact ne.symm

/-- The end of life the second step makes was owed at `m`. -/
theorem owedB {r : Bool} (he : e ∈ stepEvents p q) (kind : e.kind = .endOfLife o r) :
    ∃ d, Pending.endOfLife o d ∈ y.pending := by
  obtain ⟨z, d, rest, look, owes⟩ := ended T.reachP T.second he kind
  obtain rfl := Option.some.inj (T.same.symm.trans look)
  exact ⟨d, by rw [owes]; exact List.mem_cons_self⟩

theorem owedA {r : Bool} (he : e ∈ stepEvents m p) (kind : e.kind = .endOfLife o r) :
    ∃ d rest, x.pending = .endOfLife o d :: rest := by
  obtain ⟨z, d, rest, look, owes⟩ := ended T.reach T.first he kind
  obtain rfl := Option.some.inj (T.left.symm.trans look)
  exact ⟨d, rest, owes⟩

/-- The first step uses no object whose end of life the second's strand
owes. -/
theorem owedApart {d : Option Place} (owes : Pending.endOfLife o d ∈ y.pending) (he : e ∈ stepEvents m p)
    (use : e.kind.objectUse = some (o, v)) : False := by
  obtain ⟨there, zero⟩ := unhandled T.reach T.memB owes
  by_cases lives : Lives m p o
  · have := HandleRoom.uses_here T.premises T.reach T.first T.liveA lives he use
    omega
  · obtain ⟨e₁, he₁, kind | ⟨r, kind⟩⟩ := bounds lives
    · exact there (created T.reach T.first he₁ kind).1
    · obtain ⟨d', rest, owes'⟩ := T.owedA he₁ kind
      exact T.apartIds (owesOnce T.reach T.memA T.memB (by rw [owes']; exact List.mem_cons_self) owes)

/-- The second step uses no object whose life the first ends. -/
theorem endsFirst {r : Bool} (he : e ∈ stepEvents m p) (kind : e.kind = .endOfLife o r)
    (he' : e' ∈ stepEvents p q) (use : e'.kind.objectUse = some (o, v)) : False := by
  obtain ⟨d, rest, owes⟩ := T.owedA he kind
  have mem : Pending.endOfLife o d ∈ x.pending := by
    rw [owes]
    exact List.mem_cons_self
  obtain ⟨there, zero⟩ := unhandled T.reach T.memA mem
  by_cases lives : Lives p q o
  · have pos := HandleRoom.uses_here T.premises T.reachP T.second T.liveB lives he' use
    cases look : m.obj? o with
    | none => exact there look
    | some ob =>
      obtain ⟨loud, _, counted⟩ := Guards.stepLog T.reach T.first
      obtain ⟨ob', look', _, balance⟩ := counted o ob look
      have none_ : ((stepEvents m p).map (·.kind)).countP (Guards.gains o) = 0 := by
        rw [List.countP_eq_zero]
        intro k hk gains
        obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp hk
        obtain ⟨s, eq, ⟨z, _, _, _, _, _, look₁, empty, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, effect⟩⟩ :=
          loud e₁ he₁ (HandleRoom.gains_loud gains)
        · have at_ : m.strand? a.concerns = some z := by
            rw [eq]
            exact look₁
          obtain rfl := Option.some.inj (T.left.symm.trans at_)
          rw [owes] at empty
          cases empty
        · rw [effect] at gains
          cases gains
      rw [outstanding_some look] at zero
      rw [outstanding_some look'] at pos
      omega
  · obtain ⟨e₁, he₁, kind₁ | ⟨r₁, kind₁⟩⟩ := bounds lives
    · exact stays T.reach T.first there (created T.reachP T.second he₁ kind₁).1
    · obtain ⟨d', owes'⟩ := T.owedB he₁ kind₁
      exact T.apartIds (owesOnce T.reach T.memA T.memB mem owes')

/-! ### No order and no conflict -/

theorem noJoinB (he : e ∈ stepEvents p q) : e.kind ≠ .join a.concerns := by
  intro kind
  obtain ⟨z, look, done⟩ := T.G.ends he kind
  obtain rfl := Option.some.inj (T.left.symm.trans look)
  rw [T.two.going] at done
  cases done

theorem noJoinA (he : e ∈ stepEvents m p) : e.kind ≠ .join b.concerns := by
  intro kind
  obtain ⟨z, look, done⟩ := T.F.ends he kind
  obtain rfl := Option.some.inj (T.right.symm.trans look)
  rw [T.two.going'] at done
  cases done

/-- None of the five orders leads from the first step to the second. -/
theorem unordered (he : e ∈ stepEvents m p) (he' : e' ∈ stepEvents p q) : directE e e' = false := by
  have one := strandOf T.first T.liveA he
  have other := strandOf T.second T.liveB he'
  unfold directE
  simp only [Bool.or_eq_false_iff]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [one, other]
    exact beq_eq_false_iff_ne.mpr T.ne
  · split
    · rename_i z kind
      rw [other]
      exact beq_eq_false_iff_ne.mpr fun eq => T.F.starts he kind (by
        rw [← eq]
        exact ⟨y, T.right⟩)
    · rfl
  · split
    · rename_i z kind
      rw [one]
      exact beq_eq_false_iff_ne.mpr fun eq => T.noJoinB he' (kind.trans (congrArg EvKind.join eq.symm))
    · rfl
  · cases h : e.shared with
    | false => rfl
    | true =>
      cases h' : e'.shared with
      | false => rfl
      | true => exact (T.quiet e he e' he' h h').elim
  · split
    · rename_i kind'
      exact (T.noEffect he' kind').elim
    · rename_i i j r kind kind'
      refine beq_eq_false_iff_ne.mpr fun eq => ?_
      subst eq
      obtain ⟨d, owes⟩ := T.owedB he' kind'
      exact T.owedApart owes he (v := false) (by rw [kind]; rfl)
    · rfl

/-- No two accesses of the steps conflict. -/
theorem apart (he : e ∈ stepEvents m p) (he' : e' ∈ stepEvents p q) {z z' : Access} (kind : e.kind = .access z)
    (kind' : e'.kind = .access z') (ov : z.overlaps z' = true) : z.writes = false ∧ z'.writes = false := by
  refine Classical.byContradiction fun bad => ?_
  have one : z.writes = true ∨ z'.writes = true := by
    cases h : z.writes with
    | true => exact .inl rfl
    | false =>
      cases h' : z'.writes with
      | true => exact .inr rfl
      | false => exact absurd ⟨h, h'⟩ bad
  have strands : e.strand ≠ e'.strand := by
    rw [strandOf T.first T.liveA he, strandOf T.second T.liveB he']
    exact T.ne
  obtain ⟨G₁, G₂, split⟩ := List.append_of_mem he'
  refine (T.safe q (T.reachP.tail T.second)).2 (AdjacentRace.race_of_apart (pre := m.trace.toList)
    (F := stepEvents m p) (G₁ := G₁) (G₂ := G₂) (e := e) (e' := e') ?_ he ?_ fun u hu w hw => ?_)
  · rw [StepSquare.traced T.reachP T.second, StepSquare.traced T.reach T.first, split, List.append_assoc]
  · unfold conflictE
    rw [kind, kind']
    simp [strands, ov, one]
  · refine T.unordered hu ?_
    rw [split]
    rcases List.mem_append.mp hw with h | h
    · exact List.mem_append_left _ h
    · rw [List.mem_singleton.mp h]
      exact List.mem_append_right _ List.mem_cons_self

/-- Where one step claims a word, the other accesses no part of it. -/
theorem words (he : e ∈ stepEvents m p) (he' : e' ∈ stepEvents p q) {z z' : Access} (kind : e.kind = .access z)
    (kind' : e'.kind = .access z') (root : z.place.root = .word o) (root' : z'.place.root = .word o) :
    z.claim = false ∧ z'.claim = false := by
  have shared : ∀ {d : Event} {z : Access}, d.kind = .access z → z.place.root = .word o →
      z.kind = .read ∨ z.claim = true → d.shared = true := by
    intro d z kind root h
    unfold Event.shared
    rw [kind]
    unfold Access.shared
    simp only [root, Bool.or_eq_true, beq_iff_eq]
    exact h
  have over : z.place.path = [] ∨ z'.place.path = [] → z.overlaps z' = true := by
    intro h
    unfold Access.overlaps Place.overlaps
    rw [Bool.or_eq_true]
    rcases h with h | h
    · exact .inl (ov_covers_iff.mpr ⟨root'.trans root.symm, by rw [h]; exact List.nil_prefix⟩)
    · exact .inr (ov_covers_iff.mpr ⟨root.trans root'.symm, by rw [h]; exact List.nil_prefix⟩)
  have writes : ∀ {z : Access}, z.kind ≠ .read → z.writes ≠ false := by
    intro z no h
    simp [Access.writes, no] at h
  constructor
  · refine Classical.byContradiction fun h => ?_
    have claim : z.claim = true := by simpa using h
    by_cases more : z'.kind = .read ∨ z'.claim = true
    · exact T.quiet e he e' he' (shared kind root (.inr claim)) (shared kind' root' more)
    · obtain ⟨no, plain⟩ := not_or.mp more
      have whole := wordWhole T.reachP T.second he' kind' root' no (by simpa using plain)
      exact writes no (T.apart he he' kind kind' (over (.inr whole))).2
  · refine Classical.byContradiction fun h => ?_
    have claim : z'.claim = true := by simpa using h
    by_cases more : z.kind = .read ∨ z.claim = true
    · exact T.quiet e he e' he' (shared kind root more) (shared kind' root' (.inr claim))
    · obtain ⟨no, plain⟩ := not_or.mp more
      have whole := wordWhole T.reach T.first he kind root no (by simpa using plain)
      exact writes no (T.apart he he' kind kind' (over (.inl whole))).1

/-! ### The objects both use -/

/-- The first step leaves what stands at or under a place the second
reaches. -/
theorem kept {r t : Place} (there : Reached p q b.concerns r) (cover : r.covers t = true) :
    p.store.get? t = m.store.get? t := by
  refine (IndependentReads.untouched T.reach T.first (p := r) ?_ ?_).2.2 t cover
  · intro e he z kind writes
    rcases there with ⟨e', he', z', kind', rfl⟩ | ⟨act, name, root, mem⟩
    · cases ov : z.place.overlaps z'.place with
      | false => rfl
      | true =>
        have := (T.apart he he' kind kind' ov).1
        rw [writes] at this
        cases this
    · cases ov : z.place.overlaps r with
      | false => rfl
      | true => exact (T.foreignF he (T.G.compared mem) name (names_access kind ((overlap_root ov).trans root))).elim
  · intro act name root mem
    rcases there with ⟨e', he', z', kind', rfl⟩ | ⟨act', name', root', mem'⟩
    · exact T.foreignG he' (T.F.compared mem) name (names_access kind' root)
    · cases root.symm.trans root'
      exact T.two.apart (T.F.compared mem) (T.G.compared mem')

/-- The second step uses no object the first creates. -/
theorem createsFirst (he : e ∈ stepEvents m p) (kind : e.kind = .create o) (he' : e' ∈ stepEvents p q)
    (use : e'.kind.objectUse = some (o, v)) : False := by
  obtain ⟨absent, there⟩ := created T.reach T.first he kind
  by_cases lives : Lives p q o
  · rcases finds T.premises T.reachP T.second T.liveB lives he' use with
      ⟨r, t, w, reached, cover, get, has⟩ | ⟨z, look, holds⟩
    · exact present_of_count (HandleRoom.counts_stored T.premises T.reach
        ((T.kept reached cover).symm.trans get) has) absent
    · obtain rfl := Option.some.inj (T.same.symm.trans look)
      exact present_of_count (HandleRoom.counts_begun T.premises T.reach T.right holds) absent
  · obtain ⟨e₁, he₁, kind₁ | ⟨r₁, kind₁⟩⟩ := bounds lives
    · exact there (created T.reachP T.second he₁ kind₁).1
    · obtain ⟨d, owes⟩ := T.owedB he₁ kind₁
      exact (unhandled T.reach T.memB owes).1 absent

/-- Of any two events of the steps that use one object, one only adds or ends
a handle, and neither bounds the object's life. -/
theorem uses : RecountSide.UsedApart (stepEvents m p) (stepEvents p q) := by
  intro e he e' he' o v v' use use'
  have inside : e.kind.boundsLife = false := by
    cases kind : e.kind with
    | create i =>
      rw [kind] at use
      cases use
      exact (T.createsFirst he kind he' use').elim
    | endOfLife i r =>
      rw [kind] at use
      cases use
      exact (T.endsFirst he kind he' use').elim
    | _ => rfl
  have inside' : e'.kind.boundsLife = false := by
    cases kind : e'.kind with
    | create i =>
      rw [kind] at use'
      cases use'
      exact (foundAfter T.premises T.reach T.first T.liveA he use
        (created T.reachP T.second he' kind).1).elim
    | endOfLife i r =>
      rw [kind] at use'
      cases use'
      obtain ⟨d, owes⟩ := T.owedB he' kind
      exact (T.owedApart owes he use).elim
    | _ => rfl
  have counts : (e.kind.countsHandles || e'.kind.countsHandles) = true := by
    cases h : e.kind.countsHandles with
    | true => rfl
    | false =>
      cases h' : e'.kind.countsHandles with
      | true => rfl
      | false =>
        exfalso
        rcases statement use' inside' h' with ⟨_, kind'⟩ | kind'
        · exact T.noEffect he' kind'
        obtain ⟨z, look, holds⟩ := UseSources.completes T.reachP T.second he' kind'
        obtain rfl := Option.some.inj (T.same.symm.trans look)
        rcases statement use inside h with ⟨_, kind⟩ | kind
        · exact T.point he kind holds
        · obtain ⟨z, look, holds'⟩ := UseSources.completes T.reach T.first he kind
          obtain rfl := Option.some.inj (T.left.symm.trans look)
          exact heldApart T.reach x T.memA y T.memB T.apartIds o holds' holds
  unfold EvKind.useApart
  rw [counts, inside, inside']
  rfl

/-! ### The labels -/

/-- The first step leaves alone what the second read or changed besides. -/
theorem sparesFirst : (stepLabelOf m p a).Spares (stepLabelOf p q b) := by
  have none_ : ∀ g, (stepLabelOf p q b).guard = some g → False := by
    intro g h
    have waits : ¬ GuardPoints.Waits p b.concerns := by
      rintro ⟨z, i, hd, seen, next, look, mode⟩
      obtain rfl := Option.some.inj (T.same.symm.trans look)
      exact T.plain ⟨y, i, hd, seen, next, T.right, mode⟩
    obtain ⟨_, _, point, _⟩ := guardPoint T.guards T.reachP T.second h
    have guard := point.guard
    rw [GuardPoints.reads_none waits] at guard
    cases guard
  refine ⟨fun g h => (none_ g h).elim, fun e he => ⟨?_, T.noJoinA he, ?_, fun g h => (none_ g h).elim, ?_, ?_⟩⟩
  · exact fun kind => T.F.starts he kind ⟨y, T.right⟩
  · exact ReorderEvents.runningEvents T.reach T.first T.liveA T.still e he
  · exact fun act mem name => T.foreignF he (T.G.compared mem) name
  · intro e' he' rs kind r hr rebinds
    obtain ⟨act, name, rfl, mine⟩ := T.G.scope he' kind hr
    exact T.foreignF he mine name (StepSquare.names_of_rebinds rebinds)

/-- The second step, but for its end of the execution, leaves alone what the
first read or changed besides. -/
theorem sparesSecond : (DrainedLabel.beforeEnd ⟨stepLabelOf p q b, []⟩).Spares (stepLabelOf m p a) := by
  refine ⟨fun g h => ?_, fun e mem => ?_⟩
  · intro z hz act mem name root
    obtain ⟨_, _, point, _⟩ := guardPoint T.guards T.reach T.first h
    obtain ⟨e, he, kind⟩ := point.read hz
    exact T.foreignF he (T.G.compared mem) name (names_access kind root)
  · obtain ⟨he, last⟩ := List.mem_filter.mp mem
    refine ⟨?_, T.noJoinB he, by simpa using last, fun g h => ?_, ?_, ?_⟩
    · exact fun kind => T.G.starts he kind ⟨x, T.left⟩
    · obtain ⟨_, _, point, objects, empty⟩ := guardPoint T.guards T.reach T.first h
      refine ⟨fun i named => ⟨fun _ => T.noEffect he, fun kind => ?_⟩, fun z kind => ⟨fun _ t ht => ?_, fun writes z' hz => ?_⟩⟩
      · obtain ⟨z, look, holds⟩ := UseSources.completes T.reachP T.second he kind
        obtain rfl := Option.some.inj (T.same.symm.trans look)
        exact point.alone i (objects ▸ named) y T.memB
          (by rw [StepWalk.found_id T.right]; exact T.ne.symm) holds
      · rw [empty] at ht
        cases ht
      · obtain ⟨e₁, he₁, kind₁⟩ := point.read hz
        cases ov : z.overlaps z' with
        | false => rfl
        | true =>
          have := (T.apart he₁ he kind₁ kind (overlap_symm ov)).2
          rw [writes] at this
          cases this
    · exact fun act there name => T.foreignG he (T.F.compared there) name
    · intro e' he' rs kind r hr rebinds
      obtain ⟨act, name, rfl, mine⟩ := T.F.scope he' kind hr
      exact T.foreignG he mine name (StepSquare.names_of_rebinds rebinds)

/-- The labels let the second step be taken before the first. -/
theorem mayPass : (⟨stepLabelOf m p a, []⟩ : DrainedLabel).MayPass ⟨stepLabelOf p q b, []⟩ := by
  refine ⟨⟨T.ne, fun e he e' he' z z' kind kind' ov => ?_, fun e he e' he' i v v' use use' => ?_,
    fun e he e' he' z z' i kind kind' root root' => ?_⟩, T.sparesSecond, T.sparesFirst.1, fun e he => ?_⟩
  · exact T.apart he (List.mem_filter.mp he').1 kind kind' ov
  · exact ⟨T.uses e he e' (List.mem_filter.mp he').1 i v v' use use', List.not_mem_nil, List.not_mem_nil⟩
  · exact T.words he (List.mem_filter.mp he').1 kind kind' root root'
  · obtain ⟨start, join, last, guard, acts, scopes⟩ := T.sparesFirst.2 e he
    exact ⟨start, join, last, guard, acts, fun e' he' => scopes e' (List.mem_filter.mp he').1⟩

end Pair

end Kernel.StepsPass
