module

public import Whitefoot.ConcurrencyProof.BorrowHome
public import Whitefoot.ConcurrencyProof.JoinFrozen
public import Whitefoot.ConcurrencyProof.MemberScopes
public import Whitefoot.ConcurrencyProof.ObjectEvents
public import Whitefoot.ConcurrencyProof.StepHistory
public import Whitefoot.ConcurrencyProof.StepKeeps

/-! # A member's step leaves what a guard outside the member reads (#1959)

A step that tests the guard of an atomic statement reads the counts of claims
of the guard's words, the object's state and the places its test names. The
strand of a taken member claims no such word: a word it claims is private to
the member, whose handles no binding the outer strand reaches holds
(`wordOutside`). It writes no such place: the outer strand's context is not
the member's (`Zone.apart`), so no binding is on the side of both, and only the
outer strand holds the statement's object. A frozen object the test reads is
reached through handles that stand in such places (`selectsAlive`), so it is
alive, and nothing writes it.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel.MemberSpares

open Lineage
open Strands (setL strandAt)

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {T : CellDomain}
  {last m n u v w : Machine P} {a b s x y z p : StrandId} {k : MemberKey} {src : StepSource} {st : Strand P}
  {o : ObjId} {g : GuardReads}

/-! ## The step that tests a guard -/

/-- The step from `u` to `v` of strand `b` tests guard `g` of the statement
on `o` that `b`'s record `st` has begun, with header `h`: no other strand
holds an object the statement names, the step changes no storage, and the
strand holds each of those objects or has still begun on it after the step. -/
structure Tested (u v : Machine P) (b : StrandId) (g : GuardReads) (st : Strand P) (o : ObjId) (h : Atomic)
    (seen : List (Held × Nat)) (next : P) (t : Bool) : Prop where
  look : u.strand? b = some st
  live : st.completed = false
  pending : st.pending = []
  mode : st.mode = .atomic o h seen next
  objects : g.objects = h.held o
  words : g.words = h.words
  full : h.words.length ≤ seen.length
  test : evalTest g.objects (h.test (seen.map (·.1))) u.store [] = .ok (t, g.reads)
  alone : ∀ i ∈ g.objects, ∀ r ∈ u.strands, i ∈ r.holding → r.id = b
  store : v.store = u.store
  after : ∃ X : Strand P, v.strands = setL u.strands X ∧ X.id = b ∧ X.completed = false ∧
    ∀ i ∈ g.objects, HeldLive.Holds X i

theorem tested (step : stepBy c env u b = some v) (guard : u.guardReads b = some g) :
    ∃ st o h seen next t, Tested u v b g st o h seen next t := by
  unfold Machine.guardReads at guard
  cases look : u.strand? b with
  | none =>
    rw [look] at guard
    cases guard
  | some st =>
    rw [look] at guard
    dsimp only at guard
    split at guard <;> try contradiction
    rename_i o h seen next pending mode
    split at guard <;> try contradiction
    rename_i full
    cases guard
    obtain ⟨n, es, raw⟩ := stepBy_next step
    obtain ⟨running, ⟨st', look', active⟩, room⟩ := stepStrand_next_shape raw
    obtain rfl : st = st' := Option.some.inj (look.symm.trans look')
    have eq := ReplaySteps.commitOf step raw
    have id := foundId look
    have read : h.words[seen.length]? = none := List.getElem?_eq_none full
    have raw : atomicStep u { st with steps := st.steps + 1 } o h seen next = .next n es := by
      rw [← raw]
      simp only [stepStrand, running, look, active, room, pending, mode, Bool.false_eq_true, ↓reduceIte]
    simp only [atomicStep, read] at raw
    split at raw
    · cases raw
    · rename_i alone
      have single : ∀ i ∈ h.held o, ∀ r ∈ u.strands, i ∈ r.holding → r.id = b := by
        intro i named r hr held
        refine Classical.byContradiction fun ne =>
          alone (List.any_eq_true.mpr ⟨i, named, List.any_eq_true.mpr ⟨r, hr, ?_⟩⟩)
        simp [id, ne, held]
      split at raw
      · cases raw
      · rename_i reads test
        cases raw
        have strands : v.strands = setL u.strands (Strand.goto { st with
            steps := st.steps + 1, mode := .run, holding := h.held o, readOnly := h.readOnly } next) := by
          rw [eq]
          show setL (Machine.emit _ _ _).strands _ = setL u.strands _
          rw [Machine.emit_strands]
        refine ⟨st, o, h, seen, next, true, look, active, pending, mode, rfl, rfl, full, ?_, single, ?_,
          _, strands, (StepWalk.goto_id _ _).trans id, (StrandOrigins.goto_completed _ _).trans active,
          fun i named => .inl ?_⟩
        · simp only [test]
        · rw [eq]
          exact Machine.emit_store _ _ _
        · rw [HeldLive.goto_holding]
          exact named
      · rename_i reads test
        split at raw
        · cases raw
          have strands : v.strands = setL u.strands { st with
              steps := st.steps + 1, mode := .atomic o h [] next } := by
            rw [eq]
            rfl
          refine ⟨st, o, h, seen, next, false, look, active, pending, mode, rfl, rfl, full, ?_, single, ?_,
            _, strands, id, active, fun i named => .inr ?_⟩
          · simp only [test]
          · rw [eq]
            rfl
          · exact List.contains_iff_mem.mpr named
        · cases raw

/-- The strand has begun its statement on each object the guard names. -/
theorem Tested.begun {h : Atomic} {seen : List (Held × Nat)} {next : P} {t : Bool}
    (test : Tested u v b g st o h seen next t) {i : ObjId} (named : i ∈ g.objects) : st.mode.begun i = true := by
  rw [test.mode]
  rw [test.objects] at named
  exact List.contains_iff_mem.mpr named

/-- A guard's test reads no one-word cell, and no state but those of the
objects the statement names. -/
theorem testRoots {t : Test} {s : Store} {r : Bool} {reads : List Access} {os : List ObjId}
    (run : evalTest os t s [] = .ok (r, reads)) :
    ∀ d ∈ reads, (∀ i, d.place.root ≠ .word i) ∧ ∀ i, d.place.root = .state i → i ∈ os := by
  suffices walk : ∀ t acc, evalTest os t s acc = .ok (r, reads) →
      (∀ d ∈ acc, (∀ i, d.place.root ≠ .word i) ∧ ∀ i, d.place.root = .state i → i ∈ os) →
      ∀ d ∈ reads, (∀ i, d.place.root ≠ .word i) ∧ ∀ i, d.place.root = .state i → i ∈ os from
    walk _ _ run (by simp)
  intro t
  induction t with
  | outside => intro _ bad; cases bad
  | result =>
    intro acc ok prior
    cases ok
    exact prior
  | read p k ih =>
    intro acc ok prior
    have fine : (∀ i, p.root ≠ .word i) ∧ ∀ i, p.root = .state i → i ∈ os := by
      refine ⟨fun i root => ?_, fun i root => ?_⟩
      · simp [evalTest, root] at ok
      · refine Classical.byContradiction fun ne => ?_
        have no : ({ kind := .read, place := p } : Access).defined s os = false := by
          simp [Access.defined, Access.admitted, root, ne]
        simp [evalTest, root, no] at ok
    simp only [evalTest] at ok
    split at ok
    · cases ok
    · refine ih _ _ ok ?_
      intro d hd
      rcases List.mem_append.mp hd with old | new
      · exact prior d old
      · cases List.mem_singleton.mp new
        exact fine
    · cases ok

/-! ## The words a guard has read -/

/-- Each word a guard has read, its strand read at a step it took with the
frames it has. -/
theorem wordRead (reach : Reaches c env (Machine.start c) m) : ∀ (t : StrandId) (y : Strand P),
    m.strand? t = some y → ∀ q, StepKeeps.Read y.mode q → ∃ (u v : Machine P) (x : Strand P),
      Reaches c env (Machine.start c) u ∧ stepBy c env u t = some v ∧ Reaches c env v m ∧
        u.strand? t = some x ∧ StepKeeps.Reads x q ∧ x.frames = y.frames := by
  refine reaches_invariant (c := c) (env := env) (fun m : Machine P => ∀ (t : StrandId) (y : Strand P),
    m.strand? t = some y → ∀ q, StepKeeps.Read y.mode q → ∃ (u v : Machine P) (x : Strand P),
      Reaches c env (Machine.start c) u ∧ stepBy c env u t = some v ∧ Reaches c env v m ∧
        u.strand? t = some x ∧ StepKeeps.Reads x q ∧ x.frames = y.frames) ?_ ?_ reach
  · intro t y hy q read
    have mem : y ∈ (Machine.start c : Machine P).strands := List.mem_of_find?_eq_some hy
    have eq : y = { id := [], frames :=
        [{ point := Code.entry c, act := (Code.entryStart (P := P) c).act, origin := [] }] } :=
      List.mem_singleton.mp mem
    subst eq
    exact read.not_run.elim
  · intro m n src reach ih step t y hy q read
    have later : ∀ x, m.strand? t = some x → StepKeeps.Read x.mode q → x.frames = y.frames →
        ∃ (u v : Machine P) (x : Strand P),
          Reaches c env (Machine.start c) u ∧ stepBy c env u t = some v ∧ Reaches c env v n ∧
            u.strand? t = some x ∧ StepKeeps.Reads x q ∧ x.frames = y.frames := by
      intro x look old frames
      obtain ⟨u, v, x', pre, first, rest, there, reads, same⟩ := ih t x look q old
      exact ⟨u, v, x', pre, first, rest.tail step, there, reads, same.trans frames⟩
    have inv := FrameStep.inv_reaches reach (FrameStep.inv_start c)
    by_cases live : src = .terminate
    · subst live
      exact later y ((StrandOrigins.strand?_same (HeldLive.terminateStrands step) t).symm.trans hy) read rfl
    · by_cases same : t = src.concerns
      · subst same
        obtain ⟨x, X, look, here, keeps⟩ := StepKeeps.kept inv.record
          (fun x hx => (StepKeeps.sound reach _ x hx).fit) step live
        obtain rfl : X = y := Option.some.inj (here.symm.trans hy)
        obtain ⟨frames, old | ⟨reads, _⟩⟩ := keeps.read q read
        · exact later x look old frames.symm
        · cases src with
          | strand s => exact ⟨m, n, x, reach, step, .refl n, look, reads, frames.symm⟩
          | host s =>
            obtain ⟨_, _, _, _, _, mode, _⟩ := reads
            have look : m.strand? s = some x := look
            simp only [stepAt] at step
            split at step
            · simp only [produceStep, look, mode] at step
              cases step
            · cases step
          | terminate => exact absurd rfl live
      · obtain ⟨_, _, _, moved⟩ := (StrandOrigins.moved inv (StrandOrigins.everyone reach) step).resolve_left live
        rcases moved.others t y same hy with old | ⟨begun, _⟩
        · exact later y old read rfl
        · rw [begun.mode] at read
          exact read.not_run.elim

/-- A strand of a taken member whose launch the execution reaching `last`
passes is of a view that is not barred. -/
theorem unbarred {V : Views Q} {den : Denotes Q} (facts : MemberFacts c env J V den T last)
    (state : Lineage.State c env last m) (look : m.strand? z = some st) (live : st.completed = false)
    (taken : Taken m z k) : ((V k.origin k.site).member k.index).barred J = false := by
  have id := foundId look
  obtain ⟨site, launch, ⟨fromOrigin, number, _, hi, _⟩, _⟩ := state.launch st (lookupSelf look) live k
    (by rw [id]; exact taken)
  rw [number, fromOrigin]
  exact MemberSite.unbarred launch facts.faithful.sites facts.permitted hi

/-- A word that the guard of a strand outside a running member has read is not
of a cell created at or below the member: such a cell is private to the member
from its creation, and the guard reached the word through a handle in a
binding outside. -/
theorem wordOutside (facts : Facts (P := P) Q c env J T) (reach : Reaches c env (Machine.start c) m)
    (running : m.ended = none) (member : ∃ t, m.strand? z = some t ∧ t.member = true ∧ t.completed = false)
    (look : m.strand? b = some st) (apart : ¬ z <+: m.originOf b) {q : Place}
    (read : StepKeeps.Read st.mode q) : ∃ i, q.root = .word i ∧ ¬ z <+: i.1 := by
  obtain ⟨u, v, x, pre, step, rest, there, ⟨pending, k, h, seen, next, mode, found⟩, frames⟩ :=
    wordRead reach b st look q read
  obtain ⟨V, den, here⟩ := facts m reach
  have steps := preserves facts reach running
  have path : Reaches c env u m := .step _ _ _ (.strand b) step rest
  have state := steps.state ⟨pre, path⟩
  have sound := state.get there
  have id := foundId there
  obtain ⟨_, _, raw⟩ := stepBy_next step
  obtain ⟨_, ⟨x', look', live⟩, _⟩ := stepStrand_next_shape raw
  obtain rfl : x = x' := Option.some.inj (there.symm.trans look')
  obtain ⟨f, fs, eqf⟩ := sound.running live pending
  have source := here.faithful.stayLocal.2.2.1 u x f fs k h seen next q
    ⟨pre, v, by rw [id]; exact step, rest⟩ (List.mem_of_find?_eq_some there) mode pending eqf found
  have home : f.act.1 = m.originOf b := by
    have act := (sound.stack.frame f (by rw [eqf]; exact List.mem_cons_self)).origin
    simp only [Machine.originOf, look]
    rw [act, Strand.origin, ← frames, eqf]
  unfold Machine.guardWordSource at source
  cases root : q.root with
  | word i =>
    refine ⟨i, rfl, fun own => ?_⟩
    rw [root] at source
    simp only [Bool.and_eq_true, List.any_eq_true] at source
    obtain ⟨alive, ⟨r, held⟩, mem, hit⟩ := source
    have born : ObjectPlaces.life u i ≠ none := by
      intro absent
      rw [ObjectPlaces.life_none] at absent
      simp [Machine.liveRoot, absent] at alive
    have used : Reserved u z :=
      ((ObjectPlaces.reachedRes (ObjectPlaces.stepLaw c) (o := i) pre).2.2 born).above own
    obtain ⟨t, lookZ, marked, unfinished⟩ := member
    obtain ⟨t₀, was⟩ := (StrandTrace.growth pre path).old z used ⟨t, lookZ⟩
    obtain ⟨t', lookZ', same⟩ := (steps.interval pre state path (.refl _)).2.strand z t₀ was
    obtain rfl : t = t' := Option.some.inj (lookZ.symm.trans lookZ')
    obtain ⟨k₀, taken⟩ := state.marked t₀ (lookupSelf was) (same.member.symm.trans marked)
    rw [foundId was] at taken
    have free := unbarred here state was (same.completed unfinished) taken
    have priv : u.privateWord z (.word i) = true := by
      obtain ⟨e, recd, kind, origin⟩ :=
        ((ObjectPlaces.reachedFacts (ObjectPlaces.stepLaw c) pre).2 i (.word i) (Or.inr rfl)).creation born
      have calls := here.faithful.sites.2.2 u ⟨pre, path⟩
      unfold wordCallsIn at calls
      have atCreation := List.all_eq_true.mp calls e recd
      have word : (u.obj? i).any (·.kind == .word) = true := by
        cases ho : u.obj? i with
        | none => simp [Machine.liveRoot, ho] at alive
        | some ob =>
          cases hk : ob.kind with
          | word => simp [hk]
          | _ => simp [Machine.liveRoot, ho, hk, ObjKind.root] at alive
      simp only [kind, word, Bool.not_true, Bool.false_or] at atCreation
      have atMember := List.all_eq_true.mp atCreation (z, k₀) taken.1
      have none : J.reachesWord ((V k₀.origin k₀.site).member k₀.index).calls = false := by
        cases h : J.reachesWord ((V k₀.origin k₀.site).member k₀.index).calls with
        | false => rfl
        | true => simp [Member.barred, h] at free
      have pref : z.isPrefixOf e.origin = true := List.isPrefixOf_iff_prefix.mpr (by rw [origin]; exact own)
      simpa [pref, none] using atMember
    simp only [Machine.privateWord, Bool.and_eq_true_iff, List.contains_iff_mem] at priv
    have confined : ∀ (act : ActId) (name : String) (w : Held),
        (Root.binding act name, w) ∈ u.store.roots → i ∈ w.handleList → z <+: act.1 := by
      rintro ⟨y, j⟩ name w stored has
      have each := priv.2
      unfold Machine.handlesConfined at each
      have own := List.all_eq_true.mp each i priv.1.2
      simp only [Bool.and_eq_true, List.all_eq_true] at own
      have hit := own.1.1.2 _ stored
      simpa [has, ownRootB] using hit
    cases r with
    | binding act name =>
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.any_eq_true] at hit
      obtain ⟨rfl, direct | ⟨d, hd, via⟩⟩ := hit
      · exact apart (home ▸ confined _ name held mem (List.contains_iff_mem.mp direct))
      · cases rootD : d.root with
        | binding act' name' =>
          rw [rootD] at via
          cases get : u.store.get? d with
          | none => simp [get] at via
          | some value =>
            have has : i ∈ value.handleList := by simpa [get] using via
            obtain ⟨w', stored, has'⟩ := Store.handleAtRoot get has
            rw [rootD] at stored
            obtain ⟨act'', name'', eq, loc⟩ := state.roots _ mem d (List.mem_append_left _ hd)
            have eq : Root.binding f.act name = .binding act'' name'' := eq
            cases eq
            exact apart (home ▸ chain (confined act' name' w' stored has') (loc act' name' rootD))
        | _ => simp [rootD] at via
    | _ => simp at hit
  | _ => simp [root] at source

/-! ## The member's strand beside a statement outside -/

/-- A stretch of an execution from `m` to `last`, neither of which has ended,
at whose left end the strands stand as `Beside` says and `b` waits for no
strand above the member's. -/
structure Zone (c : C) (env : Env) (last m : Machine P) (p z a b : StrandId) (k : MemberKey) : Prop where
  steps : Preserves c env last
  ordinary : Ordinary.Advances c env last
  counted : ∀ u, PassesThrough c env last u → HandlesCountedIn u
  reach : Reaches c env (Machine.start c) m
  rest : Reaches c env m last
  beside : Beside m p z a b
  taken : Taken m z k
  free : ¬ Waits m b z

/-- A strand's id prefixes the origin it runs in. -/
theorem originUnder (state : Lineage.State c env last u) (look : u.strand? s = some st) : s <+: u.originOf s := by
  have under := (state.get look).owner.under
  rw [foundId look] at under
  simpa only [Machine.originOf, look] using under

namespace Zone

variable (zone : Zone c env last m p z a b k)
include zone

theorem state (from' : Reaches c env m u) (to : Reaches c env u last) : Lineage.State c env last u :=
  zone.steps.state ⟨append zone.reach from', to⟩

theorem contexts (h : IsContext m x) : IsContext last x :=
  (Ordinary.keepsAlong zone.ordinary zone.reach zone.rest (.refl _)).contexts x h

theorem takenAt (from' : Reaches c env m u) (to : Reaches c env u last) : Taken u z k :=
  ⟨(zone.steps.interval zone.reach (zone.state (.refl _) zone.rest) from' to).2.records _ zone.taken.1,
    zone.taken.2⟩

theorem ne : b ≠ a := by
  obtain ⟨r, look⟩ := zone.beside.there
  intro same
  exact zone.beside.outside (chain (by rw [same]; exact zone.beside.below)
    (originUnder (zone.state (.refl _) zone.rest) look))

/-- The outer strand, where it is a context, is not on the side of the
member's strand of each context boundary. -/
theorem apart (context : IsContext last b) : ¬ Ordinary.Same last a b := by
  intro same
  have start := zone.state (.refl _) zone.rest
  obtain ⟨t, look, _, live⟩ := zone.beside.member
  obtain ⟨r, there⟩ := zone.beside.there
  have under := originUnder start there
  have up : b <+: z := by
    rcases List.prefix_or_prefix_of_prefix ((same b context).mpr (self _)) zone.beside.below with h | h
    · exact h
    · exact absurd (chain h under) zone.beside.outside
  obtain ⟨x, ctx, _, pre, each⟩ := above start t (lookupSelf look) live
  rw [foundId look] at pre each
  have hit := (same x (zone.contexts ctx)).mp (chain pre zone.beside.below)
  rcases each b ⟨r, there⟩ hit up with eq | waits
  · exact zone.beside.outside (eq ▸ under)
  · exact zone.free waits

variable (from' : Reaches c env m u) (step : stepAt c env u src = some v) (to : Reaches c env v last)
  (concerns : src.concerns = a)
include from' step to concerns

/-- The member's strand ends no execution, and no statement of its takes
effect or completes. -/
theorem calm (strand : src ≠ .terminate) : ∀ e ∈ stepEvents u v,
    ∀ i, (∀ point, e.kind ≠ .atomicEffect i point) ∧ e.kind ≠ .atomicEnd i := by
  intro e he i
  have pre := append zone.reach from'
  have path : Reaches c env u last := .step _ _ _ _ step to
  obtain ⟨t, look⟩ := stepsThere pre step strand
  have state := zone.state from' path
  have member := memberBelow state (zone.takenAt from' path) look (concerns ▸ zone.beside.below)
  have sound := state.get look
  have fits := StepEvents.fitting strand step look he
  constructor
  · intro point kind
    rw [kind] at fits
    obtain ⟨_, h, seen, next, mode, _⟩ := fits
    have := (sound.atomic _ _ _ _ mode).1
    rw [member] at this
    cases this
  · intro kind
    rw [kind] at fits
    have held : i ∈ t.holding := fits
    rw [sound.empty member] at held
    cases held

omit concerns in
theorem move : Ordinary.Move last u v src.concerns := by
  have pre := append zone.reach from'
  exact zone.ordinary last u v src pre step to
    (Ordinary.stateAlong zone.ordinary ⟨pre, .step _ _ _ _ step to⟩)
    (Ordinary.compatibleAlong zone.ordinary v ⟨pre.tail step, to⟩)

end Zone

/-- At `u` strand `b` runs, holds object `o` or has begun a statement on it,
and no other strand holds it. -/
structure Guarded (u : Machine P) (b : StrandId) (o : ObjId) : Prop where
  there : ∃ y, u.strand? b = some y ∧ y.completed = false ∧ HeldLive.Holds y o
  alone : ∀ r ∈ u.strands, o ∈ r.holding → r.id = b

/-- The root of a place strand `b` reaches by its own names or through the
object `o`: a binding on its side of each context boundary, of an activation
above its origin, or the state of `o`. -/
def Base (last : Machine P) (b origin : StrandId) (o : ObjId) (r : Root) : Prop :=
  (∃ (act : ActId) (name : String), r = .binding act name ∧ Ordinary.Same last b act.1 ∧ act.1 <+: origin) ∨
    r = .state o

namespace Zone

variable (zone : Zone c env last m p z a b k) (context : IsContext last b)
include zone context

variable (from' : Reaches c env m u) (step : stepAt c env u src = some v) (to : Reaches c env v last)
  (concerns : src.concerns = a) (guarded : Guarded u b o)
include from' step to concerns guarded

/-- The member's strand writes no such place. -/
theorem write {e : Event} {acc : Access} (he : e ∈ stepEvents u v) (kind : e.kind = .access acc)
    (writes : acc.writes = true) (root : Base last b x o acc.place.root) : False := by
  have pre := append zone.reach from'
  have here : PassesThrough c env last u := ⟨pre, .step _ _ _ _ step to⟩
  have ord := Ordinary.stateAlong zone.ordinary here
  obtain ⟨t, look, live, log⟩ := (zone.move from' step to).trace
  have ok := (log.events he).2.2
  rw [kind] at ok
  have issued := Ordinary.Issued.issuable (ok.2 writes)
  obtain ⟨y, there, running, holds⟩ := guarded.there
  have alive := HeldLive.All.passed zone.counted here
  have idT : t.id = a := (foundId look).trans concerns
  have idY : y.id = b := foundId there
  have memT := List.mem_of_find?_eq_some look
  have memY := List.mem_of_find?_eq_some there
  refine zone.apart context ?_
  rcases root with ⟨act, name, root, same, _⟩ | root
  · have shared := ord.write alive (zone.counted u here) memT live issued memY running
      (by rw [root]; trivial)
      (by
        intro act' name' eq
        rw [root] at eq
        cases eq
        rw [idY]
        exact same)
      (by
        intro i eq
        rw [root] at eq
        cases eq)
    rw [idT, idY] at shared
    exact shared.symm
  · rcases issued with permit | ⟨kd, i, eq, absent⟩
    · rcases permit.held o root with held | zero
      · obtain ⟨r, hr, same, owns⟩ := (ord.support t memT live).2 o held
        rw [guarded.alone r hr owns, idT] at same
        exact same
      · obtain ⟨_, found, handle⟩ :=
          HeldLive.heldCounted (zone.counted u here) (alive y memY o holds) memY holds
        obtain ⟨_, found', empty⟩ := zero
        cases Option.some.inj (found.symm.trans found')
        exact (handle empty).elim
    · rw [root] at eq
      cases kd <;> cases eq
      obtain ⟨_, found, _⟩ := alive y memY o holds
      rw [absent] at found
      cases found

/-- So it leaves the value at such a place. -/
theorem steady {q : Place} (root : Base last b (m.originOf b) o q.root) :
    v.store.get? q = u.store.get? q := by
  have pre := append zone.reach from'
  refine Classical.byContradiction fun differs => ?_
  rcases frameWrites C P c env u v src q pre step differs with
    ⟨e, he, acc, kind, writes, over⟩ | ⟨act, name, binding, changed⟩
  · exact zone.write (x := m.originOf b) context from' step to concerns guarded he kind writes
      (by rw [JoinFrozen.overlaps_root over]; exact root)
  · rcases root with ⟨act', name', eq, _, near⟩ | eq
    · rw [eq] at binding
      cases binding
      have move := zone.move from' step to
      obtain ⟨t, look, _⟩ := move.trace
      have under := originUnder (zone.state from' (.step _ _ _ _ step to)) look
      have below : z <+: src.concerns := concerns ▸ zone.beside.below
      exact zone.beside.outside (chain (chain below under) (chain (move.acts _ changed).above near))
    · rw [eq] at binding
      cases binding

omit context in
/-- The outer strand still holds or has begun on its object, alone. -/
theorem next (strand : src ≠ .terminate) : Guarded v b o := by
  have pre := append zone.reach from'
  obtain ⟨y, there, running, holds⟩ := guarded.there
  refine ⟨⟨y, StrandSteps.otherKeeps pre step there (concerns ▸ zone.ne) running, running, holds⟩, ?_⟩
  intro r hr owns
  refine Classical.byContradiction fun ne => ?_
  have quiet : ¬ StepKeeps.Told u v o := by
    rintro ⟨e, he, ⟨point, kind⟩ | kind⟩
    · exact (zone.calm from' step to concerns strand e he o).1 point kind
    · exact (zone.calm from' step to concerns strand e he o).2 kind
  obtain ⟨r', hr', ne', owns'⟩ := (StepKeeps.holders pre step quiet).mp ⟨r, hr, ne, owns⟩
  exact ne' (guarded.alone r' hr' owns')

end Zone

/-- The same, back over a step of the member's strand. -/
theorem Zone.back (zone : Zone c env last m p z a b k) (from' : Reaches c env m u)
    (step : stepAt c env u src = some v) (to : Reaches c env v last) (concerns : src.concerns = a)
    (strand : src ≠ .terminate) (there : Present u b) (guarded : Guarded v b o) : Guarded u b o := by
  have pre := append zone.reach from'
  obtain ⟨y, look⟩ := there
  obtain ⟨y', look', running, holds⟩ := guarded.there
  have kept := StrandSteps.otherFound pre step look (concerns ▸ zone.ne) look'
  obtain rfl : y = y' := Option.some.inj (kept.symm.trans look')
  refine ⟨⟨y, look, running, holds⟩, fun r hr owns => ?_⟩
  refine Classical.byContradiction fun ne => ?_
  have quiet : ¬ StepKeeps.Told u v o := by
    rintro ⟨e, he, ⟨point, kind⟩ | kind⟩
    · exact (zone.calm from' step to concerns strand e he o).1 point kind
    · exact (zone.calm from' step to concerns strand e he o).2 kind
  obtain ⟨r', hr', ne', owns'⟩ := (StepKeeps.holders pre step quiet).mpr ⟨r, hr, ne, owns⟩
  exact ne' (guarded.alone r' hr' owns')

/-- Steps that all concern strand `a`, none the host's termination. -/
inductive Runs (c : C) (env : Env) (a : StrandId) : Machine P → Machine P → Prop where
  | refl (u : Machine P) : Runs c env a u u
  | step (u v w : Machine P) (src : StepSource) : src.concerns = a → src ≠ .terminate →
      stepAt c env u src = some v → Runs c env a v w → Runs c env a u w

theorem Runs.reaches (h : Runs c env a u v) : Reaches c env u v := by
  induction h with
  | refl => exact .refl _
  | step u v w src _ _ step _ ih => exact .step u v w src step ih

theorem Zone.run (zone : Zone c env last m p z a b k) (context : IsContext last b)
    (path : Runs c env a u v) : Reaches c env m u → Reaches c env v last → Guarded u b o →
    Guarded v b o ∧ ∀ q, Base last b (m.originOf b) o q.root → v.store.get? q = u.store.get? q := by
  induction path with
  | refl => exact fun _ _ guarded => ⟨guarded, fun _ _ => rfl⟩
  | step u v w src concerns strand step tail ih =>
    intro from' to guarded
    have rest := append tail.reaches to
    obtain ⟨done, same⟩ := ih (from'.tail step) to (zone.next from' step rest concerns guarded strand)
    exact ⟨done, fun q base => (same q base).trans
      (zone.steady context from' step rest concerns guarded base)⟩

/-! ## The frozen objects a guard's test reads -/

theorem storedAlive {i : ObjId} {q : Place} {h : Held} (live : StoredHandlesLive u)
    (get : u.store.get? q = some h) (has : i ∈ h.handleList) : HeldLive.Alive u i := by
  obtain ⟨w, stored, has'⟩ := Store.handleAtRoot get has
  exact live _ stored i has'

/-- An object a route at `u` keeps alive is alive at `w` too, where the places
of its first handles have the values they have at `u`. -/
theorem routeAlive {ls : List FrozenBorrow.Link} {i : ObjId} (chain : FrozenBorrow.Chain ls i)
    (still : ∀ t, HeldLive.Alive u t → HeldLive.Alive w t →
      w.store.root? (.frozen t) = u.store.root? (.frozen t))
    (liveU : StoredHandlesLive u) (liveW : StoredHandlesLive w) :
    (∀ l ∈ ls, l.atStore u.store) →
    (∀ l ∈ ls, ((∃ act name, l.place.root = .binding act name) ∨ ∃ t, l.place.root = .state t) →
      w.store.get? l.place = u.store.get? l.place) → HeldLive.Alive u i ∧ HeldLive.Alive w i := by
  have self (l : FrozenBorrow.Link) : l.obj ∈ (Held.owned (.handle l.obj)).handleList := List.mem_cons_self
  induction chain with
  | first l base =>
    intro links base'
    have get := links l List.mem_cons_self
    exact ⟨storedAlive liveU get (self l),
      storedAlive liveW ((base' l List.mem_cons_self base).trans get) (self l)⟩
  | @inner ls t l _ root ih =>
    intro links base'
    have get := links l List.mem_cons_self
    have outer := ih (fun x h => links x (List.mem_cons_of_mem _ h)) fun x h => base' x (List.mem_cons_of_mem _ h)
    have same : w.store.get? l.place = u.store.get? l.place := by
      simp only [Store.get?, root, still t outer.1 outer.2]
    exact ⟨storedAlive liveU get (self l), storedAlive liveW (same.trans get) (self l)⟩

/-- An object a strand selects at `u` through the places it reads is alive at
`w` too, where those places have the values they have at `u`. -/
theorem selectsAlive {kept : ObjId → Prop} {f : Frame P} {source : Place → Prop} {i : ObjId}
    (base : ∀ q, LocalTo [u.store] f.act st.reach.redirect q →
      ((∃ act name, q.root = .binding act name) ∨ ∃ t, q.root = .state t ∧ t ∈ st.reach.holding) →
      w.store.get? q = u.store.get? q)
    (still : ∀ t, HeldLive.Alive u t → HeldLive.Alive w t →
      w.store.root? (.frozen t) = u.store.root? (.frozen t))
    (liveU : StoredHandlesLive u) (liveW : StoredHandlesLive w)
    (borrowed : ∀ t, kept t → HeldLive.Alive u t ∧ HeldLive.Alive w t)
    (sel : SelectsHandle kept u.store st f source i) : HeldLive.Alive u i ∧ HeldLive.Alive w i := by
  induction sel with
  | selected _ loc get has root =>
    exact ⟨storedAlive liveU get has, storedAlive liveW ((base _ loc root).trans get) has⟩
  | @frozen t q h i _ _ root get has ih =>
    have same : w.store.get? q = u.store.get? q := by
      simp only [Store.get?, root, still t ih.1 ih.2]
    exact ⟨storedAlive liveU get has, storedAlive liveW (same.trans get) has⟩
  | @field t q h i here _ root get has =>
    have ih := borrowed t here
    have same : w.store.get? q = u.store.get? q := by
      simp only [Store.get?, root, still t ih.1 ih.2]
    exact ⟨storedAlive liveU get has, storedAlive liveW (same.trans get) has⟩

theorem aliveKept {i : ObjId} (reach : Reaches c env (Machine.start c) u) (path : Reaches c env u v)
    (before : HeldLive.Alive u i) (after : HeldLive.Alive v i) :
    v.store.root? (.frozen i) = u.store.root? (.frozen i) := by
  obtain ⟨_, found, _⟩ := before
  obtain ⟨_, found', live⟩ := after
  exact frozenRootKept C P c env env u u v i reach (.refl _) path (by simp [found]) (by simp [found', live])

/-! ## The guard and the member's step -/

/-- The step from `ua` to `va` of the member's strand leaves what the guard's
test of the step from `ub` to `vb` reads, and that test reads no binding but
of an activation above its strand's origin. The member's strand takes only its
own steps from `w`, where the outer strand stands alone at its object, to
`ua`; the storage at `w` is what the test read, or the test comes at `va`. -/
theorem Zone.keeps (zone : Zone c env last m p z a b k) (facts : Facts (P := P) Q c env J T)
    (handles : ∀ u : Machine P, Reaches c env (Machine.start c) u → StoredHandlesLive u)
    (running : last.ended = none) {ua va ub vb : Machine P}
    (toW : Reaches c env m w) (path : Runs c env a w ua) (step : stepAt c env ua src = some va)
    (concerns : src.concerns = a) (strand : src ≠ .terminate) (tail : Reaches c env va last)
    (outer : stepBy c env ub b = some vb) (guard : ub.guardReads b = some g)
    (toB : Reaches c env m ub) (restB : Reaches c env ub last) (record : ub.strand? b = m.strand? b)
    (guarded : ∀ i ∈ g.objects, Guarded w b i) (link : (w.store = ub.store ∧ Reaches c env ub w) ∨ ub = va) :
    (∀ e ∈ stepEvents ua va, g.Keeps e) ∧ ∀ r ∈ g.reads, Local (ub.originOf b) r.place := by
  obtain ⟨st, o, h, seen, next, t, test⟩ := tested outer guard
  have targeted : o ∈ g.objects := by
    rw [test.objects]
    exact h.target_mem_held o
  have reachB := append zone.reach toB
  have toA := append toW path.reaches
  have reachA := append zone.reach toA
  have restA : Reaches c env ua last := .step _ _ _ _ step tail
  have reachV := reachA.tail step
  have origin : ub.originOf b = m.originOf b := by simp only [Machine.originOf, record]
  have state := zone.state toB restB
  have sound := state.get test.look
  have id := foundId test.look
  have mem := List.mem_of_find?_eq_some test.look
  obtain ⟨plain, le⟩ := sound.atomic _ _ _ _ test.mode
  have len : seen.length = h.words.length := Nat.le_antisymm le test.full
  have context : IsContext last b :=
    (Ordinary.keepsAlong zone.ordinary reachB restB (.refl _)).contexts b ⟨st, test.look, plain⟩
  obtain ⟨f, fs, frames⟩ := sound.running test.live test.pending
  have hf : f ∈ st.frames := by rw [frames]; exact List.mem_cons_self
  have home : f.act.1 = st.origin := by
    rw [(sound.stack.frame f hf).origin, Strand.origin, frames]
  have here : ub.originOf b = st.origin := by simp only [Machine.originOf, test.look]
  obtain ⟨V, den, after⟩ := facts vb (reachB.tail (s := .strand b) outer)
  obtain ⟨sources, places⟩ := after.faithful.stayLocal.2.2.2 ub st f fs o h seen next t g.reads
    ⟨reachB, .step _ _ _ (.strand b) outer (.refl _)⟩ mem test.mode frames len (by rw [← test.objects]; exact test.test)
  have sources := sources ⟨reachB, vb, by rw [id]; exact outer, .refl _⟩
  rw [← test.objects] at sources
  have under : ∀ q, LocalTo [ub.store] f.act st.reach.redirect q → Local (ub.originOf b) q := by
    intro q loc
    rw [here, ← home]
    exact state.roots.localTo (a := f.act) (by rw [home]; exact sound.safe) loc
  have point := (Ordinary.stateAlong zone.ordinary ⟨reachB, restB⟩).point
    (HeldLive.All.passed zone.counted ⟨reachB, restB⟩)
    (Ordinary.keepsAlong zone.ordinary reachB restB (.refl _)).contexts
  have based : ∀ q, LocalTo [ub.store] f.act st.reach.redirect q →
      ((∃ act name, q.root = .binding act name) ∨ ∃ i ∈ g.objects, q.root = .state i) →
      ∃ i ∈ g.objects, Base last b (m.originOf b) i q.root := by
    rintro q loc (⟨act, name, root⟩ | ⟨i, named, root⟩)
    · have same := point.selected st mem f hf q loc act name root
      rw [id] at same
      exact ⟨o, targeted, .inl ⟨act, name, root, same, origin ▸ under q loc act name root⟩⟩
    · exact ⟨i, named, .inr root⟩
  have runs := fun (i : ObjId) (named : i ∈ g.objects) => zone.run context path toW restA (guarded i named)
  have sameV : ∀ q, (∃ i ∈ g.objects, Base last b (m.originOf b) i q.root) →
      va.store.get? q = ua.store.get? q := by
    rintro q ⟨i, named, base⟩
    exact zone.steady context toA step tail concerns (runs i named).1 base
  have baseA : ∀ q, (∃ i ∈ g.objects, Base last b (m.originOf b) i q.root) →
      ua.store.get? q = ub.store.get? q := by
    intro q base
    rcases link with ⟨store, _⟩ | rfl
    · obtain ⟨i, named, base⟩ := base
      rw [(runs i named).2 q base, store]
    · exact (sameV q base).symm
  have stillA : ∀ i, HeldLive.Alive ub i → HeldLive.Alive ua i →
      ua.store.root? (.frozen i) = ub.store.root? (.frozen i) := by
    intro i before now
    rcases link with ⟨_, ahead⟩ | rfl
    · exact aliveKept reachB (append ahead path.reaches) before now
    · exact (aliveKept reachA (.step _ _ _ _ step (.refl _)) now before).symm
  have stillV : ∀ i, HeldLive.Alive ub i → HeldLive.Alive va i →
      va.store.root? (.frozen i) = ub.store.root? (.frozen i) := by
    intro i before now
    rcases link with ⟨_, ahead⟩ | rfl
    · exact aliveKept reachB ((append ahead path.reaches).tail step) before now
    · rfl
  have redirect : ({ st with holding := g.objects } : Strand P).reach.redirect = st.reach.redirect := by
    rw [reachRedirect, reachRedirect]
  have holding : ({ st with holding := g.objects } : Strand P).reach.holding = g.objects := by
    rw [test.objects] <;> rfl
  have selected : ∀ q, LocalTo [ub.store] f.act ({ st with holding := g.objects } : Strand P).reach.redirect q →
      ((∃ act name, q.root = .binding act name) ∨
        ∃ t, q.root = .state t ∧ t ∈ ({ st with holding := g.objects } : Strand P).reach.holding) →
      ∃ i ∈ g.objects, Base last b (m.originOf b) i q.root := by
    intro q loc root
    rw [redirect] at loc
    refine based q loc (root.imp (fun h => h) ?_)
    rintro ⟨i, eq, held⟩
    rw [holding] at held
    exact ⟨i, held, eq⟩
  -- A route of the strand starts at a binding: it holds no state while it waits.
  have borrowed {x : Machine P} (reachX : StoredHandlesLive x)
      (still : ∀ i, HeldLive.Alive ub i → HeldLive.Alive x i → x.store.root? (.frozen i) = ub.store.root? (.frozen i))
      (same : ∀ q, (∃ i ∈ g.objects, Base last b (m.originOf b) i q.root) → x.store.get? q = ub.store.get? q) :
      ∀ i, FrozenBorrow.Order.Keeps ub st.id i → HeldLive.Alive ub i ∧ HeldLive.Alive x i := by
    rintro i ⟨ls, route⟩
    refine routeAlive route.path.chain still (handles ub reachB) reachX (fun l h => (route.path.links l h).1) ?_
    rintro l h (⟨act, name, root⟩ | ⟨t, root⟩)
    · refine same _ ⟨o, targeted, .inl ⟨act, name, root, ?_, ?_⟩⟩
      · have here := (route.origin l h).later reachB restB
          ((FrameStep.inv_reaches reachB (FrameStep.inv_start c)).ids st mem) (route.path.links l h).1 root
        rw [id] at here
        exact here
      · have near := (route.origin l h).near act name root
        rw [id, origin] at near
        exact near
    · obtain ⟨x, look, _, holds⟩ := route.holding l h t root
      rw [id, test.look] at look
      cases look
      rw [StepHistory.waitsUnheld reachB b st _ _ _ _ test.look test.mode] at holds
      cases holds
  refine ⟨fun e he => ?_, fun r hr => under _ (places r hr)⟩
  refine ⟨fun i _ => zone.calm toA step tail concerns strand e he i,
    fun acc kind => ⟨fun claim q hq same => ?_, fun writes r hr => ?_⟩⟩
  · -- a claim
    rw [test.words] at hq
    obtain ⟨i, found⟩ := List.mem_iff_getElem?.mp hq
    have lt := (List.getElem?_eq_some_iff.mp found).1
    have lookM : m.strand? b = some st := record.symm.trans test.look
    obtain ⟨j, root, away⟩ := wordOutside facts zone.reach (openOfReaches zone.rest running)
      zone.beside.member lookM zone.beside.outside
      (q := q) ⟨_, h, seen, next, i, test.mode, by omega, found⟩
    have unended := openOfReaches tail running
    obtain ⟨V', den', now⟩ := facts va reachV
    have start := (preserves facts reachV unended).state ⟨zone.reach, toA.tail step⟩
    obtain ⟨d, lookZ, _, live⟩ := zone.beside.member
    have free := unbarred now start lookZ live zone.taken
    have recorded : e ∈ va.trace.toList := List.mem_of_mem_drop he
    have pre : z <+: e.origin := by
      rcases StepEvents.source step he with ⟨_, eq, _, look⟩ | ⟨_, _, other⟩
      · rw [eq]
        exact chain (concerns ▸ zone.beside.below) (originUnder (zone.state toA restA) look)
      · rw [kind] at other
        cases other
    have priv := now.faithful.sites.wordPrivate ⟨reachV, .refl _⟩ recorded kind
      (by simp [Access.shared, ← same, root, claim]) pre (zone.takenAt (toA.tail step) tail).1 free
    rw [← same, root] at priv
    simp only [Machine.privateWord, Bool.and_eq_true_iff, List.contains_iff_mem] at priv
    have each := priv.2
    unfold Machine.handlesConfined at each
    have own := List.all_eq_true.mp each j priv.1.2
    simp only [Bool.and_eq_true] at own
    exact away (List.isPrefixOf_iff_prefix.mp own.1.1.1)
  · -- a write
    refine Bool.eq_false_iff.mpr fun over => ?_
    have same : acc.place.root = r.place.root := JoinFrozen.overlaps_root over
    obtain ⟨noWord, onlyState⟩ := testRoots test.test r hr
    cases root : r.place.root with
    | binding act name =>
      obtain ⟨i, named, base⟩ := based _ (places r hr) (.inl ⟨act, name, root⟩)
      exact zone.write (x := m.originOf b) context toA step tail concerns (runs i named).1 he kind writes
        (by rw [same]; exact base)
    | constant name =>
      exact reaches_spares_constants reachV (List.mem_of_mem_drop he) kind writes name (same.trans root)
    | state i =>
      exact zone.write (x := m.originOf b) context toA step tail concerns (runs i (onlyState i root)).1 he kind
        writes (.inr (by rw [same, root]))
    | word i => exact noWord i root
    | frozen i =>
      obtain ⟨prior, rest, split⟩ := List.append_of_mem hr
      have source := sources.1 prior r rest split
      unfold HandleSource at source
      rw [root] at source
      obtain ⟨_, aliveA⟩ := source.1.elim (selectsAlive (st := { st with holding := g.objects }) (w := ua)
        (fun q loc base => baseA q (selected q loc base)) stillA
        (handles ub reachB) (handles ua reachA) (borrowed (handles ua reachA) stillA baseA))
        (borrowed (handles ua reachA) stillA baseA i)
      have fromV := fun q base => (sameV q base).trans (baseA q base)
      obtain ⟨_, aliveV⟩ := source.1.elim (selectsAlive (st := { st with holding := g.objects }) (w := va)
        (fun q loc base => (sameV q (selected q loc base)).trans (baseA q (selected q loc base))) stillV
        (handles ub reachB) (handles va reachV) (borrowed (handles va reachV) stillV fromV))
        (borrowed (handles va reachV) stillV fromV i)
      obtain ⟨_, foundV, liveV⟩ := aliveV
      have absent := (ObjectPlaces.frozenEvents reachA (.step _ _ _ _ step (.refl _)) i
        (by simp [foundV, liveV]) e he acc kind (same.trans root)
        (by intro read; simp [Access.writes, read] at writes)).2.2
      obtain ⟨_, foundA, _⟩ := aliveA
      rw [absent] at foundA
      cases foundA

end Kernel.MemberSpares
