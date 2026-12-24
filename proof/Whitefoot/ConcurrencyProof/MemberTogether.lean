import Whitefoot.ConcurrencyProof.HandleEnds
import Whitefoot.ConcurrencyProof.MemberRepeat

/-!
# A member's step and a step outside it from one machine (#1958)

Both steps are taken from machine `m` (`Together`). They need not stand in one
trace: of two host calls the first can be the last the host allows. So each
access and use is judged at `m`. A binding or a state that both steps access
lies between two members of one taken site, whose steps `MemberRepeat` keeps
apart (`Together.accesses`). Of an object both use, neither step ends the last
handle, since a place outside the member that the member accessed holds one
that neither step takes (`Together.leaves`). Where both end handles of a
shared object, those the member's step ends are in one value it releases, which
the other step leaves as it is; the place just named holds another one, so a
handle is left after both (`Together.leavesShared`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for part L12's simulation.
-/

namespace Kernel
namespace MemberTogether

open Lineage HeldLive StrandTrace StrandOrder MemberBeside MemberObjects MemberStands MemberCleanup MemberWords
open MemberHolders MemberOutside MemberSharedHandles MemberRepeat HandleEnds
open MemberRowPairs (Makes)

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {R : Place → Owned → Prop}
  {m n u m₁ m₂ : Machine P} {src src' : StepSource} {w v z : StrandId} {k : MemberKey}
  {o i : ObjId} {e e' : Event} {a a' : Access} {b b' : Bool} {p q : Place}

/-! ## A member ends handles only in a release -/

/-- Where a member's step ends a handle, it releases a value and ends the
handles in it. -/
theorem memberEnds (I : Inner c env.unordered J R z k u n src) (ends : 0 < ended u n o) :
    ∃ p v, u.store.get? p = some (.owned v) ∧ ended u n o = v.handles.count o ∧
      ∃ e ∈ stepEvents u n, e.kind = .access { kind := .consume, place := p } := by
  obtain ⟨V, den, facts⟩ := I.law.facts u I.reach
  obtain ⟨x, _, mv⟩ := moves I.reach I.step I.live
  have look := mv.before
  have member : x.member = true := I.inner _ x I.below look
  have step := I.step
  rw [strandSource I.state I.step I.live look member] at step
  obtain ⟨b, es, raw, eq, count, mem⟩ := endsRaw I.reach step ends
  obtain ⟨going, ⟨y, look', active'⟩, room⟩ := stepStrand_next_shape raw
  have active : x.completed = false := by
    rw [Option.some.inj (look.symm.trans look')]
    exact active'
  rcases rowOrLate (I.state.get look) member with late | ⟨owes, mode⟩
  · rcases late with owes | ⟨owes, ids, cells, next, mode⟩
    · obtain ⟨r, rest, pend⟩ := List.exists_cons_of_ne_nil owes
      rw [stepStrand_pending going look active room pend] at raw
      obtain ⟨p, walk, v, is, get, made, w, more, rel, after⟩ := owedEnds raw mem
      subst is
      have resources := (facts.resources u ⟨I.reach, .refl _⟩ x (List.mem_of_find?_eq_some look) member).2
      rw [pend] at resources
      have perm := resources.1 v get
      refine ⟨p, v, get, ?_, ?_⟩
      · rw [count, made, countMap]
        exact perm.count_eq o
      · have makes : Makes u b [{ kind := .consume, place := p }] := by
          rw [after]
          exact Makes.set (releaseMakes rel) _
        obtain ⟨_, new, trace, each⟩ := makes (FrameStep.inv_reaches I.reach (FrameStep.inv_start c)).record
        rw [eq, ObjectPlaces.newEvents (n := commit b es) trace]
        exact (each _).mpr (List.mem_singleton.mpr rfl)
    · exfalso
      have raw' : stepStrand c env.unordered u x.id = .next b es := by
        rw [Machine.strand?_id look]
        exact raw
      obtain ⟨_, _, _, _, _, _, none⟩ := (FrameSites.joining_shape going (lookupSelf look) active owes mode).mp raw'
      rw [none] at mem
      cases mem
  · exfalso
    obtain ⟨f, callers, store, evs, ctl, ran, _⟩ := ranOf look owes mode raw
    rcases ranControl look ran raw mem with ⟨h, d, next, eq⟩ | ⟨_, _, held⟩
    · have context := I.state.contextOfWait (lookupSelf look) active ⟨I.reach, .refl _⟩ facts.faithful.sites
        facts.permitted mode owes ran.frames ran.row (by rw [eq]; rfl)
      rw [member] at context
      cases context
    · exact I.noStatement look (.inl held)

/-! ## An object's cleanup -/

/-- A step that cleans up an object and is no cleanup of a frozen or one-word
one cleans up a shared one. -/
theorem owingShared (good : MemberStands.Good c env m) (step : stepAt c env m src = some n)
    (live : src ≠ .terminate) (own : m.sourceCleans src = false) (owes : Owing m src o) : OfShared m o := by
  obtain ⟨_, _, mv⟩ := moves good.reach step live
  obtain ⟨s, x, rfl, look, over⟩ := owes
  have active : x.completed = false := mv.adds.active _ _ rfl look
  have mem := List.mem_of_find?_eq_some look
  cases over with
  | @life r rest ob owes found alive =>
    by_cases kind : ob.kind = .shared
    · exact ⟨ob, found, kind⟩
    · rw [cleans_end look active owes found kind] at own
      cases own
  | @release walk rest ob owes found dead =>
    rcases (inv good.reach).owes x mem _ (by rw [owes]; exact List.mem_cons_self) with
      ⟨i, d, found', _, _, eq⟩ | ⟨_, adm⟩
    · have root : Root.state o = d.kind.root i := congrArg Place.root eq
      have both : d.kind = .shared ∧ o = i := by
        cases kind : d.kind <;> simp [kind, ObjKind.root] at root
        exact ⟨rfl, root⟩
      exact ⟨d, by rw [both.2]; exact found', both.1⟩
    · have held : o ∈ x.reach.holding :=
        ChildWrites.writeHolding_sub (ObjectPlaces.admittedState adm (x := o) rfl)
      exact absurd ⟨ob, found, (inv good.reach).dead _ _ found dead⟩ (not_zero (good.reached look active held))

/-- An object that stands so for a step has a record. -/
theorem stands_there {s t : StrandId} {O : Prop} (good : MemberStands.Good c env m) (h : Stands m s t o False O) :
    m.obj? o ≠ none := by
  cases h with
  | fresh _ no => exact no.elim
  | held look active holds => exact counted_there (good.reached look active holds)
  | test look mode => exact counted_there (good.holds look (begun_holds mode))
  | owed zero => exact zero_there zero

/-- An access of a step, in the trace after it. -/
theorem accessHere (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    (live : src ≠ .terminate) (he : e ∈ stepEvents m n) (kind : e.kind = .access a) :
    e ∈ n.trace.toList ∧ e.strand = src.concerns ∧ src.concerns <+: e.origin := by
  obtain ⟨_, _, mv⟩ := moves reach step live
  rcases StepEvents.source step he with ⟨es, eo, _⟩ | ⟨_, v, other⟩
  · exact ⟨List.mem_of_mem_drop he, es, by rw [eo]; exact (ownerOf reach mv.before).under⟩
  · rw [kind] at other
    cases other

/-! ## The two steps -/

/-- A step of a strand under member `z` and one of a strand outside it, both
from `m`, and neither a cleanup of a frozen or one-word object. -/
structure Together (c : C) (env : Env) (J : Judges Q) (R : Place → Owned → Prop) (m : Machine P) (z : StrandId)
    (k : MemberKey) (src src' : StepSource) (m₁ m₂ : Machine P) : Prop where
  law : Law (P := P) c env.unordered J R
  beside : Beside c env.unordered m z k src.concerns src'.concerns
  first : stepAt c env.unordered m src = some m₁
  live : src ≠ .terminate
  own : m.sourceCleans src = false
  second : stepAt c env.unordered m src' = some m₂
  live' : src' ≠ .terminate
  own' : m.sourceCleans src' = false

namespace Together

variable (T : Together c env J R m z k src src' m₁ m₂)
include T

theorem reach : Reaches c env.unordered (Machine.start c) m := T.beside.reach

theorem reach₁ : Reaches c env.unordered (Machine.start c) m₁ := T.reach.tail T.first

theorem reach₂ : Reaches c env.unordered (Machine.start c) m₂ := T.reach.tail T.second

theorem good : MemberStands.Good c env.unordered m := T.law.good T.reach

theorem kept : SharedHandlesKept m z :=
  sharedHandlesKept T.law T.reach (running_of_stepAt T.first) z k T.beside.mem T.beside.taken T.beside.busy

theorem inner : Inner c env.unordered J R z k m m₁ src :=
  ⟨T.law, T.reach, T.beside.mem, T.beside.taken, T.beside.busy, T.first, T.live, T.beside.inside⟩

theorem outer : Outer c env.unordered J R m z k m m₂ src' :=
  MemberSharedHandles.outer T.law T.reach T.beside.mem T.beside.taken T.beside.busy T.second T.live'
    T.beside.outside T.kept

theorem ne : src.concerns ≠ src'.concerns := fun eq => T.beside.outside (by rw [← eq]; exact T.beside.inside)

/-- The two steps do not both create one object. -/
theorem notBoth (absent : m.obj? o = none) (there : m₁.obj? o ≠ none) (there' : m₂.obj? o ≠ none) : False := by
  refine T.beside.outside ?_
  rw [← born T.reach T.second absent there', born T.reach T.first absent there]
  exact T.beside.inside

/-- The two steps do not both clean up one object. -/
theorem notBothOver (owes : Owing m src o) (owes' : Owing m src' o) : False := by
  have shared := owingShared T.good T.first T.live T.own owes
  refine T.outer.owed o shared owes' ?_
  obtain ⟨s, x, eq, look, over⟩ := owes
  refine (T.kept.owed x (List.mem_of_find?_eq_some look) o shared (over_owes over)).mpr ?_
  rw [Machine.strand?_id look, ← show src.concerns = s by rw [eq]; rfl]
  exact T.beside.below

/-! ### Accesses -/

/-- Under two members of one taken site the two steps overlap only where both
read. -/
theorem siblings (match' : MemberPrefixesMatch) (defined : TakenMemberStepsDefined) (two : Siblings m w v)
    (pre : w <+: src.concerns) (pre' : v <+: src'.concerns) (he : e ∈ stepEvents m m₁)
    (he' : e' ∈ stepEvents m m₂) (kind : e.kind = .access a) (kind' : e'.kind = .access a')
    (over : a.overlaps a' = true) (lives : Lives m src.concerns src'.concerns a.place.root) :
    a.writes = false ∧ a'.writes = false := by
  have state := T.beside.state
  obtain ⟨x, _, mv⟩ := moves T.reach T.first T.live
  obtain ⟨y, _, mv'⟩ := moves T.reach T.second T.live'
  obtain ⟨k₀, l₀, hk, hl, taken, taken', _⟩ := id two
  have member := membersUnder state hk taken _ x pre mv.before
  have member' := membersUnder state hl taken' _ y pre' mv'.before
  obtain ⟨kx, key⟩ := state.marked x (lookupSelf mv.before) member
  obtain ⟨ky, key'⟩ := state.marked y (lookupSelf mv'.before) member'
  rw [Machine.strand?_id mv.before] at key
  rw [Machine.strand?_id mv'.before] at key'
  have first := T.first
  have second := T.second
  rw [strandSource state T.first T.live mv.before member] at first
  rw [strandSource state T.second T.live' mv'.before member'] at second
  have A : Pair c env J R m w v src.concerns src'.concerns x y kx ky m₁ m₂ :=
    ⟨T.law, T.reach, running_of_stepAt T.first, two, pre, pre', mv.before, mv'.before, key, key', member, member', first, second⟩
  exact A.apart match' defined he he' kind kind' over lives

/-- No word is accessed by both steps. -/
theorem words (he : e ∈ stepEvents m m₁) (he' : e' ∈ stepEvents m m₂) (kind : e.kind = .access a)
    (kind' : e'.kind = .access a') (root : a.place.root = .word i) (root' : a'.place.root = .word i) : False := by
  obtain ⟨_, _, facts₁⟩ := T.law.facts m₁ T.reach₁
  obtain ⟨_, _, facts₂⟩ := T.law.facts m₂ T.reach₂
  exact T.beside.wordOutside facts₂ (.refl _) T.reach (.refl m) T.second T.live' rfl T.beside.outside T.own' he'
    kind' root' (T.beside.wordInside facts₁ (.refl _) T.reach T.first rfl T.beside.inside T.own he kind root)

/-- No two accesses of the two steps overlap with a write or a consumption. -/
theorem accesses (match' : MemberPrefixesMatch) (defined : TakenMemberStepsDefined) (he : e ∈ stepEvents m m₁)
    (he' : e' ∈ stepEvents m m₂) (kind : e.kind = .access a) (kind' : e'.kind = .access a')
    (over : a.overlaps a' = true) : a.writes = false ∧ a'.writes = false := by
  have same : a.place.root = a'.place.root := StorePut.overlaps_root over
  obtain ⟨_, _, facts₁⟩ := T.law.facts m₁ T.reach₁
  obtain ⟨_, _, facts₂⟩ := T.law.facts m₂ T.reach₂
  obtain ⟨mem, es, _⟩ := accessHere T.reach T.first T.live he kind
  obtain ⟨mem', es', _⟩ := accessHere T.reach T.second T.live' he' kind'
  cases r : a.place.root with
  | binding act name =>
    have r' : a'.place.root = .binding act name := same.symm.trans r
    rcases T.beside.sides.apart with ⟨d, nd, ⟨y, hy, no⟩, sep⟩ | ⟨w, v, two, pre, pre'⟩
    · exfalso
      obtain ⟨y₁, hy₁, keep₁, _⟩ := (keepsStep T.reach T.first T.live).records _ _ hy
      obtain ⟨y₂, hy₂, keep₂, _⟩ := (keepsStep T.reach T.second T.live').records _ _ hy
      have iso := startedStrandIsolated C P c env.unordered m₁ facts₁.values facts₁.reached
        facts₁.faithful.stayLocal d e a act.1 act.2 name nd ⟨y₁, hy₁, keep₁.member.trans no⟩ mem kind r
      have iso' := startedStrandIsolated C P c env.unordered m₂ facts₂.values facts₂.reached
        facts₂.faithful.stayLocal d e' a' act.1 act.2 name nd ⟨y₂, hy₂, keep₂.member.trans no⟩ mem' kind' r'
      rw [es] at iso
      rw [es'] at iso'
      exact sep (iso.trans iso'.symm)
    · exact T.siblings match' defined two pre pre' he he' kind kind' over (.inl (by rw [r]; trivial))
  | constant name =>
    constructor
    · cases h : a.writes with
      | false => rfl
      | true => exact absurd r (reaches_spares_constants T.reach₁ mem kind h name)
    · cases h : a'.writes with
      | false => rfl
      | true => exact absurd (same.symm.trans r) (reaches_spares_constants T.reach₂ mem' kind' h name)
  | state i =>
    have good := T.good
    have use := stateUse T.reach T.first (T.law.receives m T.reach) he kind r
    have use' := stateUse T.reach T.second (T.law.receives m T.reach) he' kind' (same.symm.trans r)
    rcases standsHere (z := src'.concerns) T.reach T.first T.live use with ⟨absent, there⟩ | stands
    · rcases standsHere (z := src.concerns) T.reach T.second T.live' use' with ⟨_, there'⟩ | stands'
      · exact (T.notBoth absent there there').elim
      · exact absurd absent (stands_there good stands')
    · rcases standsHere (z := src.concerns) T.reach T.second T.live' use' with ⟨absent, _⟩ | stands'
      · exact absurd absent (stands_there good stands)
      · cases meet good T.beside.sides T.beside.quiet stands stands' with
        | fresh _ no => exact no.elim
        | owed _ owes owes' => exact (T.notBothOver owes.1 owes'.1).elim
        | held _ look look' active active' holds holds' =>
          obtain ⟨h, hh, own, under, under'⟩ := commonHolder T.law.atomic T.reach look look' active active'
            holds holds'
          obtain ⟨w, v, two, pre, pre'⟩ := heldSiblings T.reach T.beside.sides under under'
          exact T.siblings match' defined two pre pre' he he' kind kind' over
            (.inr ⟨i, h.id, h, r, strand?_of_nodup (strandIds_nodup T.reach) hh,
              fun eq => T.beside.sides.down (eq ▸ under'), fun eq => T.beside.sides.up (eq ▸ under), .inl own⟩)
  | frozen i =>
    have r' : a'.place.root = .frozen i := same.symm.trans r
    have rows₁ := T.law.rows m₁ T.reach₁
    have rows₂ := T.law.rows m₂ T.reach₂
    cases valueUse T.reach T.first rows₁ T.own he kind (.inl r) with
    | made _ absent there =>
      cases valueUse T.reach T.second rows₂ T.own' he' kind' (.inl r') with
      | made _ _ there' => exact (T.notBoth absent there there').elim
      | selected _ _ _ _ _ alive =>
        obtain ⟨_, found, _⟩ := HandleOrder.there_of_live (HandleOrder.live_of_root alive)
        rw [absent] at found
        cases found
      | guard _ _ _ source => simp [Machine.guardWordSource, r'] at source
    | selected _ _ _ _ _ alive _ frozen =>
      cases valueUse T.reach T.second rows₂ T.own' he' kind' (.inl r') with
      | made _ absent _ =>
        obtain ⟨_, found, _⟩ := HandleOrder.there_of_live (HandleOrder.live_of_root alive)
        rw [absent] at found
        cases found
      | selected _ _ _ _ _ _ _ frozen' => exact ⟨frozen r, frozen' r'⟩
      | guard _ _ _ source => simp [Machine.guardWordSource, r'] at source
    | guard _ _ _ source => simp [Machine.guardWordSource, r] at source
  | word i => exact (T.words he he' kind kind' r (same.symm.trans r)).elim

/-! ### Uses of objects -/

/-- Both steps use an object only where it has a handle, and then one of the
two uses only counts handles. -/
theorem bothCounted (he : e ∈ stepEvents m m₁) (he' : e' ∈ stepEvents m m₂)
    (use : e.kind.objectUse = some (o, b)) (use' : e'.kind.objectUse = some (o, b')) :
    HeldLive.Counted m o ∧ e.kind.useApart e'.kind = true := by
  have good := T.good
  have first := objectUse T.law.moves T.reach T.first (T.law.rows m₁ T.reach₁) good.counted
    (T.law.counted T.reach₁) good.all he use
  have second := objectUse T.law.moves T.reach T.second (T.law.rows m₂ T.reach₂) good.counted
    (T.law.counted T.reach₂) good.all he' use'
  have zero {s : StepSource} (h : Owing m s o) : OtherStep.Zero m o := by
    obtain ⟨_, _, _, look, over⟩ := h
    exact over.zero T.reach (List.mem_of_find?_eq_some look)
  cases first with
  | made _ absent there =>
    cases second with
    | made _ _ there' => exact (T.notBoth absent there there').elim
    | counts _ counted => exact absurd absent (counted_there counted)
    | statement _ _ _ counted => exact absurd absent (counted_there counted)
    | over _ owes => exact absurd absent (zero_there (zero owes))
  | over _ owes =>
    cases second with
    | made _ absent => exact absurd absent (zero_there (zero owes))
    | counts _ counted => exact absurd (zero owes) (not_zero counted)
    | statement _ _ _ counted => exact absurd (zero owes) (not_zero counted)
    | over _ owes' => exact (T.notBothOver owes owes').elim
  | statement _ look holds => exact (T.beside.quiet.none look holds).elim
  | counts eq counted =>
    obtain ⟨only, no⟩ := counts_only eq
    refine ⟨counted, ?_⟩
    cases second with
    | made _ absent => exact absurd absent (counted_there counted)
    | counts eq' => simp [EvKind.useApart, only, no, (counts_only eq').2]
    | statement eq' => simp [EvKind.useApart, only, no, statement_only eq']
    | over _ owes => exact absurd (zero owes) (not_zero counted)

/-- The step outside leaves a handle at a place that the member accessed, or
accesses in its step. -/
theorem leaves (match' : MemberPrefixesMatch) (defined : TakenMemberStepsDefined) (shared : OfShared m o)
    (held : m.heldAt o (.place q) = true)
    (near : Near m z (fun _ => True) q ∨
      ∃ d ∈ stepEvents m m₁, ∃ b, d.kind = .access b ∧ b.place.covers q = true) :
    m₂.heldAt o (.place q) = true := by
  have O := T.outer
  have alive := live_place (T.law.owned T.reach) held
  rcases near with near | ⟨d, hd, b, dk, cov⟩
  · exact O.stillHeld alive shared held (.inr ⟨q, rfl, near⟩)
  · rcases (T.law.moves C P c env.unordered m m₂ src' T.reach T.second T.good.counted
      (T.law.counted T.reach₂) o).2.1 alive _ held with still | taken
    · exact still
    · exfalso
      simp only [Machine.takes, Bool.or_eq_true] at taken
      rcases taken with wrote | ends
      · obtain ⟨f, hf, wrote⟩ := List.any_eq_true.mp wrote
        split at wrote
        · rename_i g kind
          simp only [Bool.and_eq_true] at wrote
          rw [(T.accesses match' defined hd hf dk kind (overlaps_of_covers cov wrote.2)).2] at wrote
          cases wrote.1
        · cases wrote
      · split at ends
        · rename_i s l name root
          simp only [Bool.and_eq_true] at ends
          obtain ⟨f, hf, kind⟩ := List.any_eq_true.mp ends.2
          have kind : f.kind = .join s := by simpa using kind
          obtain ⟨_, _, facts₁⟩ := T.law.facts m₁ T.reach₁
          obtain ⟨mem, es, home⟩ := accessHere T.reach T.first T.live hd dk
          exact O.noJoinedAt facts₁ (keepsStep T.reach T.first T.live) hf kind mem
            (by rw [es]; exact T.beside.below) (by rw [es]; exact home) dk
            ((StrandLocal.covers_root cov).symm.trans root) rfl
        · cases ends

/-- Of a shared object both steps use, the member accessed a place outside it
that holds a handle, or accesses one in its step. -/
theorem source (shared : OfShared m o) (he : e ∈ stepEvents m m₁) (he' : e' ∈ stepEvents m m₂)
    (use : e.kind.objectUse = some (o, b)) (use' : e'.kind.objectUse = some (o, b')) :
    ∃ q, m.heldAt o (.place q) = true ∧ ¬ OwnRoot z q.root ∧ (Near m z (fun _ => True) q ∨
      ∃ d ∈ stepEvents m m₁, ∃ b, d.kind = .access b ∧ b.place.covers q = true) :=
  (T.inner.usesPlace T.kept (sharedStep T.reach T.first shared)
    (T.outer.uses (sharedStep T.reach T.second shared) he' use') he use).2

/-- Neither step ended the last handle of a shared object that both use. -/
theorem noLast (match' : MemberPrefixesMatch) (defined : TakenMemberStepsDefined) (he : e ∈ stepEvents m m₁)
    (he' : e' ∈ stepEvents m m₂) (use : e.kind.objectUse = some (o, b)) (use' : e'.kind.objectUse = some (o, b')) :
    o ∉ lastSharedEnds m m₁ ∧ o ∉ lastSharedEnds m m₂ := by
  have there := counted_there (T.bothCounted he he' use use').1
  constructor
  · intro mem
    have shared := sharedBefore T.reach T.first (MemberLastEnds.last_shared mem) there
    obtain ⟨_, held, _⟩ := T.inner.uses T.kept (sharedStep T.reach T.first shared)
      (T.outer.uses (sharedStep T.reach T.second shared) he' use') he use
    exact not_zero (place_counted (T.law.counted T.reach₁) (T.law.owned T.reach₁) held) (last_zero mem)
  · intro mem
    have shared := sharedBefore T.reach T.second (MemberLastEnds.last_shared mem) there
    obtain ⟨_, held, _, near⟩ := T.source shared he he' use use'
    have still := T.leaves match' defined shared held near
    exact not_zero (place_counted (T.law.counted T.reach₂) (T.law.owned T.reach₂) still) (last_zero mem)

/-- The labels of the two steps are apart. -/
theorem apart (match' : MemberPrefixesMatch) (defined : TakenMemberStepsDefined) :
    (drainedLabelOf m m₁ src).Apart (drainedLabelOf m m₂ src') := by
  refine ⟨T.ne, ?_, ?_, ?_⟩
  · intro e he e' he' a a' kind kind' over
    exact T.accesses match' defined he he' kind kind' over
  · intro e he e' he' o b b' use use'
    exact ⟨(T.bothCounted he he' use use').2, T.noLast match' defined he he' use use'⟩
  · intro e he e' he' a a' i kind kind' root root'
    exact (T.words he he' kind kind' root root').elim

/-! ### Handles that both steps end -/

/-- The step outside leaves the bindings of each activation that began under
the member. -/
theorem protects (running : m₂.ended = none) : Lineage.Protected m m₂ z := by
  obtain ⟨V, den, facts⟩ := T.law.facts m₂ T.reach₂
  have keeps : Preserves c env.unordered m₂ := by
    apply preservesOfRows facts.faithful.stayLocal running
    intro a b t turn mode pending run
    exact turn.row facts.faithful.stayLocal facts.faithful.sites facts.permitted
      (Lineage.controls c env.unordered running) mode pending run
  have state := keeps.state ⟨T.reach, .step _ _ _ _ T.second (.refl _)⟩
  exact (keeps m m₂ src' T.reach T.second (.refl _) state).protect z T.beside.busy fun sub => T.beside.outside sub

/-- The step outside leaves a value of the member's own that holds a handle of
a shared object. -/
theorem ownStays (running : m₂.ended = none) (own : OwnRoot z p.root)
    (none : ¬ ∃ i, p.root = .frozen i ∨ p.root = .word i) : m₂.store.get? p = m.store.get? p := by
  have O := T.outer
  refine Classical.byContradiction fun changed => ?_
  rcases frameWrites C P c env.unordered m m₂ src' p T.reach T.second changed with
    ⟨f, hf, g, kind, _, over⟩ | ⟨act, name, root, acts⟩
  · have same : g.place.root = p.root := StorePut.overlaps_root over
    cases r : p.root with
    | binding act name => exact O.noBinding hf kind (same.trans r) (own_binding.mp (r ▸ own))
    | state i => exact O.noState hf kind (same.trans r) (own_state.mp (r ▸ own))
    | frozen i => exact none ⟨i, .inl r⟩
    | word i => exact none ⟨i, .inr r⟩
    | constant name =>
      rw [r] at own
      simp [OwnRoot, ownRootB] at own
  · rw [root] at own
    exact acts (T.protects running act (own_binding.mp own)).1

/-- Of a shared object whose handles both steps end, the two leave one. -/
theorem leavesShared (match' : MemberPrefixesMatch) (defined : TakenMemberStepsDefined) :
    m.LeavesShared (drainedLabelOf m m₁ src) (drainedLabelOf m m₂ src') := by
  intro o ob found kind ends ends'
  have ends : 0 < ended m m₁ o := ends
  have ends' : 0 < ended m m₂ o := ends'
  show ended m m₁ o + ended m m₂ o < ob.handles
  have shared : OfShared m o := ⟨ob, found, kind⟩
  have used {n : Machine P} (h : 0 < ended m n o) :
      ∃ e ∈ stepEvents m n, e.kind.objectUse = some (o, false) := by
    obtain ⟨e, he, is⟩ := List.countP_pos_iff.mp h
    have is : e.kind = .handleEnd o := beq_iff_eq.mp is
    exact ⟨e, he, by rw [is]; rfl⟩
  obtain ⟨e, he, use⟩ := used ends
  obtain ⟨e', he', use'⟩ := used ends'
  obtain ⟨q, held, out, near⟩ := T.source shared he he' use use'
  have still := T.leaves match' defined shared held near
  obtain ⟨p, v, get, count, d, hd, dk⟩ := memberEnds T.inner ends
  have has : o ∈ v.handles := List.count_pos_iff.mp (by rw [← count]; exact ends)
  have own : OwnRoot z p.root := Classical.byContradiction fun no => by
    have none := ((T.law.handles m₁ T.reach₁).members m m₁ src T.reach T.first (.refl _)).2 z k T.beside.mem
      T.beside.taken T.beside.inside d hd _ dk rfl no (.owned v) get
    rw [holds_shared (h := .owned v) shared has] at none
    cases none
  have running := endsRunning T.reach T.second T.live' ends'
  have get₂ : m₂.store.get? p = some (.owned v) :=
    (T.ownStays running own (heldRoot T.reach (T.law.handles m T.reach).frozen shared get has)).trans get
  obtain ⟨ob₂, found₂, after⟩ := handlesAfter T.reach T.second found ends'
  obtain ⟨ob', found', alive⟩ := HandleOrder.there_of_live (live_place (T.law.owned T.reach₂) still)
  cases Option.some.inj (found₂.symm.trans found')
  have less := countLeft T.reach₂ (T.law.counted T.reach₂) found₂ alive get₂ still
    (fun eq => out (by rw [eq]; exact own))
  omega

end Together

end MemberTogether
end Kernel
