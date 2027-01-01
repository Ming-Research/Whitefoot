module

public import Whitefoot.ConcurrencyProof.CleanupMachines
public import Whitefoot.ConcurrencyProof.FrameSites
public import Whitefoot.ConcurrencyProof.MemberLastEnds
public import Whitefoot.ConcurrencyProof.MemberRowPairs
public import Whitefoot.ConcurrencyProof.SerialMember
public import Whitefoot.OwnProofs.OccupiedReleases

/-!
# Steps of two sibling members from one machine (#1958)

Two strands under two members of one taken site each take a step from one
machine. Where both run rows, `MemberRowPairs.rowsApart` keeps the accesses
apart. A member's other steps are those it owes and its joins. Such a step
makes no effect that waits for a turn, so the strand takes it after the other
one's step as well (`Pair.repeats`), and there it makes every access it made
before: a release takes the same place, and a join reads and writes the same
cells, copies and results, whatever values it finds in the cells. The other
step leaves the copies as they were (`Pair.protects`), so none that was filled
is missing. The two steps then stand in one trace, whose accesses the site's
permission separates (`Pair.apart`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for part L12's simulation.
-/

@[expose] public section


namespace Kernel
namespace MemberRepeat

open MemberRowPairs (Makes makesWrite silent)

section
variable {P : Type} {m m' n n' u u' v v' u₁ v₁ : Machine P} {y : StrandId} {hs hs' : List ObjId}
  {ps : List Pending} {p : Place} {o : ObjId} {st : Strand P} {e e' : List Effect}

/-! ## A member's owed steps -/

theorem endMakes {r : Option Place} (ok : endHandle m y o r = .ok (n, ps)) : Makes m n [] := by
  simp only [endHandle] at ok
  split at ok
  · cases ok
  · split at ok
    · cases ok
    · split at ok <;>
        (cases ok; exact Makes.before (Makes.emit _ _ (silent (by simp))) rfl rfl)

theorem endsMakes : ∀ {os : List ObjId} {m n : Machine P} {ps : List Pending},
    endHandles m y os = .ok (n, ps) → Makes m n []
  | [], m, n, ps, ok => by
    simp only [endHandles, Except.ok.injEq, Prod.mk.injEq] at ok
    rw [← ok.1]
    exact .none rfl rfl
  | o :: os, m, n, ps, ok => by
    simp only [endHandles] at ok
    split at ok
    · cases ok
    · rename_i first
      split at ok
      · cases ok
      · rename_i rest
        cases ok
        exact (endMakes first).trans (endsMakes rest)

theorem releaseMakes {walk : Owned → List ObjId} (ok : release walk m y p = .ok (n, ps)) :
    Makes m n [{ kind := .consume, place := p }] := by
  unfold release at ok
  split at ok
  · rename_i h store _ _
    have one : Makes m (({ m with store } : Machine P).emit y [.access { kind := .consume, place := p }])
        [{ kind := .consume, place := p }] := Makes.before (Makes.emit _ _ (by simp)) rfl rfl
    dsimp only at ok
    split at ok
    · cases ok
      exact one
    · cases ok
      exact one
    · refine one.trans (Makes.trans (ws := []) (ws' := []) ?_ (endsMakes ok))
      split
      · exact .none rfl rfl
      · exact Makes.emit _ _ (silent (by simp))
  · cases ok

theorem lifeMakes (ok : endOfLife m y o none = .ok (n, ps)) : Makes m n [] := by
  simp only [endOfLife] at ok
  split at ok
  · cases ok
  · split at ok
    · cases ok
    · split at ok
      · cases ok
        exact Makes.before (Makes.emit _ _ (silent (by simp))) rfl rfl
      · cases ok

/-- A step a member owes makes the same accesses wherever it is taken. -/
theorem pendingAgain {q : Pending} (plain : ∀ o r, q = .endOfLife o r → r = none)
    (h : pendingStep m st q = .next n e) (h' : pendingStep m' st q = .next n' e') :
    ∃ ws, Makes m n ws ∧ Makes m' n' ws := by
  cases q with
  | release p walk =>
    refine ⟨[{ kind := .consume, place := p }], ?_, ?_⟩
    · cases rel : release walk m st.id p with
      | error why => simp [pendingStep, rel] at h
      | ok r =>
        obtain ⟨w, pend⟩ := r
        simp only [pendingStep, rel] at h
        cases h
        exact Makes.set (releaseMakes rel) _
    · cases rel : release walk m' st.id p with
      | error why => simp [pendingStep, rel] at h'
      | ok r =>
        obtain ⟨w, pend⟩ := r
        simp only [pendingStep, rel] at h'
        cases h'
        exact Makes.set (releaseMakes rel) _
  | endOfLife o r =>
    obtain rfl := plain o r rfl
    refine ⟨[], ?_, ?_⟩
    · cases life : endOfLife m st.id o none with
      | error why => simp [pendingStep, life] at h
      | ok r =>
        obtain ⟨w, pend⟩ := r
        simp only [pendingStep, life] at h
        cases h
        exact Makes.set (lifeMakes life) _
    · cases life : endOfLife m' st.id o none with
      | error why => simp [pendingStep, life] at h'
      | ok r =>
        obtain ⟨w, pend⟩ := r
        simp only [pendingStep, life] at h'
        cases h'
        exact Makes.set (lifeMakes life) _
  | drop act =>
    refine ⟨[], ?_, ?_⟩
    · simp only [pendingStep] at h
      split at h
      · cases h
      · cases h
        exact Makes.set (Makes.drop (Makes.emit _ _ (silent (JoinWrites.endQuiet _ _))) _) _
    · simp only [pendingStep] at h'
      split at h'
      · cases h'
      · cases h'
        exact Makes.set (Makes.drop (Makes.emit _ _ (silent (JoinWrites.endQuiet _ _))) _) _

theorem pendingRuns {q : Pending} (defined : ∀ why, pendingStep m st q ≠ .stop (.stuck why)) :
    ∃ n e, pendingStep m st q = .next n e := by
  cases q with
  | release p walk =>
    cases rel : release walk m st.id p with
    | error why => exact (defined why (by simp only [pendingStep, rel])).elim
    | ok r =>
      simp only [pendingStep, rel]
      exact ⟨_, _, rfl⟩
  | endOfLife o r =>
    cases life : endOfLife m st.id o r with
    | error why => exact (defined why (by simp only [pendingStep, life])).elim
    | ok r =>
      simp only [pendingStep, life]
      exact ⟨_, _, rfl⟩
  | drop act =>
    by_cases work : (m.store.activation act).any Held.releaseWork = true
    · exact (defined whyTailRelease (by simp only [pendingStep, work, ↓reduceIte])).elim
    · exact PendingStep.dropRuns (Bool.eq_false_iff.mpr work)

/-- An owed step is no host effect. -/
theorem pendingFree {q : Pending} (h : pendingStep m st q = .next n e) : Effect.host ∉ e := by
  cases q with
  | drop act =>
    simp only [pendingStep] at h
    split at h
    · cases h
    · cases h
      exact List.not_mem_nil
  | release p walk =>
    obtain ⟨_, _, _, _, _, only⟩ := owedStep (fun a eq => by cases eq) h
    intro mem
    obtain ⟨_, eq⟩ := only _ mem
    cases eq
  | endOfLife o r =>
    obtain ⟨_, _, _, _, _, only⟩ := owedStep (fun a eq => by cases eq) h
    intro mem
    obtain ⟨_, eq⟩ := only _ mem
    cases eq

/-- With every order open a step that is no host effect has its turn. -/
theorem turns {env : Env} (free : Effect.host ∉ e) : stepInTurn env.unordered m y e = true := by
  unfold stepInTurn
  rw [List.all_eq_true]
  intro i _
  split
  · next x hx =>
    exact inTurn_unordered _ _ _ _ _ fun is => (free (is ▸ List.mem_of_getElem? hx)).elim
  · rfl

/-! ## The reductions and results of a join -/

/-- The copies hold the same at `u` and at `v`. -/
def SameCopies (acts : List ActId) (u v : Machine P) : Prop :=
  ∀ a ∈ acts, ∀ i sub,
    u.store.get? ⟨(copyPlace a i).root, sub⟩ = v.store.get? ⟨(copyPlace a i).root, sub⟩

/-- From `u` to `u'` and from `v` to `v'` the second makes every access the
first makes. -/
def Again (u u' v v' : Machine P) : Prop :=
  ∃ ws ws', Makes u u' ws ∧ Makes v v' ws' ∧ ∀ a ∈ ws, a ∈ ws'

variable {acts : List ActId}

theorem Again.refl : Again u u v v :=
  ⟨[], [], .none rfl rfl, .none rfl rfl, fun _ h => h⟩

theorem Again.trans (f : Again u u₁ v v₁) (g : Again u₁ u' v₁ v') : Again u u' v v' := by
  obtain ⟨ws, ws', a, b, sub⟩ := f
  obtain ⟨xs, xs', a', b', sub'⟩ := g
  exact ⟨ws ++ xs, ws' ++ xs', a.trans a', b.trans b', fun d hd =>
    List.mem_append.mpr ((List.mem_append.mp hd).imp (sub d) (sub' d))⟩

/-- A write leaves what another root holds. -/
theorem writeOther {h : Held} (ok : lifecycleWrite m y hs p h = .ok n) {r : Root} (ne : r ≠ p.root) (sub : Path) :
    n.store.get? ⟨r, sub⟩ = m.store.get? ⟨r, sub⟩ := by
  obtain ⟨_, store, put, rfl⟩ := MemberRowControl.writeParts ok
  rw [Machine.emit_store]
  obtain ⟨w, rfl, _, _⟩ := Occupancy.put_root put
  exact FrameStep.get?_of_root (q := ⟨r, sub⟩) (Store.root?_setRoot_other m.store w ne)

theorem writeAgain {h h' : Held} (ok : lifecycleWrite u y hs p h = .ok u')
    (ok' : lifecycleWrite v y hs' p h' = .ok v') : Again u u' v v' :=
  ⟨_, _, makesWrite ok, makesWrite ok', fun _ h => h⟩

/-- The accesses among events. -/
def accessesOf (ks : List EvKind) : List Access :=
  ks.filterMap fun
    | .access a => some a
    | _ => none

theorem mem_accesses {ks : List EvKind} (a : Access) : EvKind.access a ∈ ks ↔ a ∈ accessesOf ks := by
  unfold accessesOf
  rw [List.mem_filterMap]
  constructor
  · intro h
    exact ⟨_, h, rfl⟩
  · rintro ⟨k, hk, eq⟩
    cases k with
    | access b =>
      cases eq
      exact hk
    | _ => cases eq

theorem emitAgain (u v : Machine P) (y : StrandId) (ks : List EvKind) :
    Again u (u.emit y ks) v (v.emit y ks) :=
  ⟨_, _, Makes.emit u y mem_accesses, Makes.emit v y mem_accesses, fun _ h => h⟩

/-- The place a part's cell reaches is none of the copies'. -/
def Away (acts : List ActId) (r : StrandReach) (x : CellPart) : Prop :=
  ∀ a ∈ acts, ∀ i, (copyPlace a i).root ≠ (x.cell.redirectBy r.redirect).root

theorem cellAgain {r : StrandReach} {cl : CellPart} (same : SameCopies acts u v) (away : Away acts r cl)
    (ok : reduceCell u y r acts cl = .ok u') (ok' : reduceCell v y r acts cl = .ok v') :
    SameCopies acts u' v' ∧ Again u u' v v' := by
  cases fam : cl.family with
  | op identity combine =>
    obtain ⟨_, _, _, w⟩ := FrameSites.op_shape fam ok
    obtain ⟨_, _, _, w'⟩ := FrameSites.op_shape fam ok'
    refine ⟨fun a ha i sub => ?_, (emitAgain u v y _).trans (writeAgain w w')⟩
    rw [writeOther w (away a ha i), writeOther w' (away a ha i), Machine.emit_store, Machine.emit_store]
    exact same a ha i sub
  | mark constant =>
    rw [FrameSites.mark_shape fam] at ok ok'
    have marks : FrameSites.marked v acts cl = FrameSites.marked u acts cl := by
      unfold FrameSites.marked
      have each : ∀ a ∈ acts, v.store.get? (cl.copy a) = u.store.get? (cl.copy a) := fun a ha =>
        (same a ha cl.index cl.sub).symm
      clear ok ok' same away
      induction acts with
      | nil => rfl
      | cons a acts ih =>
        rw [List.any_cons, List.any_cons, each a List.mem_cons_self,
          ih fun b mem => each b (List.mem_cons_of_mem _ mem)]
    rw [marks] at ok'
    by_cases some_ : FrameSites.marked u acts cl = true
    · rw [ite_eq_left some_] at ok ok'
      refine ⟨fun a ha i sub => ?_, (emitAgain u v y _).trans (writeAgain ok ok')⟩
      rw [writeOther ok (away a ha i), writeOther ok' (away a ha i), Machine.emit_store, Machine.emit_store]
      exact same a ha i sub
    · rw [ite_eq_right some_] at ok ok'
      cases ok
      cases ok'
      refine ⟨fun a ha i sub => ?_, emitAgain u v y _⟩
      rw [Machine.emit_store, Machine.emit_store]
      exact same a ha i sub

theorem partsAgain {r : StrandReach} : ∀ (parts : List CellPart) {u v : Machine P}, SameCopies acts u v →
    (∀ x ∈ parts, Away acts r x) → reduceParts u y r acts parts = .ok u' →
    reduceParts v y r acts parts = .ok v' → Again u u' v v'
  | [], u, v, _, _, ok, ok' => by
    simp only [reduceParts, Except.ok.injEq] at ok ok'
    subst ok ok'
    exact .refl
  | cl :: parts, u, v, same, away, ok, ok' => by
    simp only [reduceParts] at ok ok'
    split at ok
    · rename_i first
      split at ok'
      · rename_i first'
        have one := cellAgain same (away cl List.mem_cons_self) first first'
        exact one.2.trans (partsAgain parts one.1 (fun x h => away x (List.mem_cons_of_mem _ h)) ok ok')
      · cases ok'
    · cases ok

theorem cellsAgain {r : StrandReach} {cells : List Cell} (same : SameCopies acts u v)
    (away : ∀ x : CellPart, x.In cells → Away acts r x) (ok : reduceCells u y r acts 0 cells = .ok u')
    (ok' : reduceCells v y r acts 0 cells = .ok v') : Again u u' v v' := by
  unfold reduceCells at ok ok'
  rw [← joinedParts_congr (fun a ha i => same a ha i []) cells 0] at ok'
  refine (emitAgain u v y _).trans (partsAgain _ (fun a ha i sub => ?_) (fun x h => away x (joinedParts_in h)) ok ok')
  rw [Machine.emit_store, Machine.emit_store]
  exact same a ha i sub

theorem strand_of (h : n.strands = m.strands) (t : StrandId) : n.strand? t = m.strand? t := by
  unfold Machine.strand?
  rw [h]

theorem resultsAgain {r : StrandReach} : ∀ (ids : List StrandId) {u v : Machine P},
    (∀ t ∈ ids, u.strand? t = v.strand? t) → joinResults u y r ids = .ok u' →
    joinResults v y r ids = .ok v' → Again u u' v v'
  | [], u, v, _, ok, ok' => by
    simp only [joinResults, Except.ok.injEq] at ok ok'
    subst ok ok'
    exact .refl
  | i :: is, u, v, same, ok, ok' => by
    have rest : ∀ t ∈ is, u.strand? t = v.strand? t := fun t h => same t (List.mem_cons_of_mem _ h)
    have here := same i List.mem_cons_self
    simp only [joinResults] at ok ok'
    rw [← here] at ok'
    cases look : u.strand? i with
    | none =>
      simp only [look] at ok ok'
      exact resultsAgain is rest ok ok'
    | some x =>
      simp only [look] at ok ok'
      cases to : x.resultTo with
      | none =>
        simp only [to] at ok ok'
        exact resultsAgain is rest ok ok'
      | some d =>
        cases res : x.result with
        | none => exact absurd ok (by simp [to, res])
        | some h =>
          simp only [to, res] at ok ok'
          split at ok
          · rename_i first
            split at ok'
            · rename_i first'
              have one := writeAgain first first'
              refine one.trans (resultsAgain is (fun t h => ?_) ok ok')
              rw [strand_of (lifecycleWrite_strands first), strand_of (lifecycleWrite_strands first')]
              exact rest t h
            · cases ok'
          · cases ok

theorem dropMakes {ws : List Access} (f : Makes m n ws) (as : List ActId) : Makes m (n.dropActivations as) ws := f

variable {C : Type} [Code C P] {c : C} {env : Env} {ids : List StrandId} {cells : List Cell} {next : P}

/-- Where two machines hold the same records of the strands it joins and the
same copies of their members, a join makes at the second every
access it makes at the first. -/
theorem joinAgain (going : u.ended = none) (going' : v.ended = none) (look : u.strand? st.id = some st)
    (look' : v.strand? st.id = some st) (active : st.completed = false) (owes : st.pending = [])
    (mode : st.mode = .joining ids cells next) (copies : SameCopies (ids.map fun i => (i, 0)) u v)
    (away : ∀ x : CellPart, x.In cells → Away (ids.map fun i => (i, 0)) st.reach x)
    (same : ∀ t ∈ ids, u.strand? t = v.strand? t) (run : stepStrand c env.unordered u st.id = .next u' e)
    (run' : stepStrand c env.unordered v st.id = .next v' e') :
    ∃ ws ws', Makes u u' ws ∧ Makes v v' ws' ∧ ∀ a ∈ ws, a ∈ ws' := by
  obtain ⟨u₂, u₃, _, red, res, rfl, _⟩ := (FrameSites.joining_shape going look active owes mode).mp run
  obtain ⟨v₂, v₃, _, red', res', rfl, _⟩ := (FrameSites.joining_shape going' look' active owes mode).mp run'
  have one := emitAgain u v st.id (ids.map EvKind.join)
  have two := cellsAgain (fun a ha i sub => by
    rw [Machine.emit_store, Machine.emit_store]
    exact copies a ha i sub) away red red'
  have same₂ : ∀ t ∈ ids, u₂.strand? t = v₂.strand? t := by
    intro t ht
    rw [strand_of (OwnStep.reduceCells_strands cells red), strand_of (OwnStep.reduceCells_strands cells red'),
      strand_of (Machine.emit_strands _ _ _), strand_of (Machine.emit_strands _ _ _)]
    exact same t ht
  obtain ⟨ws, ws', f, f', sub⟩ := (one.trans two).trans (resultsAgain ids same₂ res res')
  have quiet (w : Machine P) : Makes w
      (w.emit st.id ((ids.map fun i => (i, 0)).flatMap (activationEnd w))) [] :=
    Makes.emit _ _ (silent (JoinWrites.flatQuiet fun x => JoinWrites.endQuiet _ x))
  exact ⟨_, _, Makes.set (dropMakes (f.trans (quiet u₃)) _) _, Makes.set (dropMakes (f'.trans (quiet v₃)) _) _,
    fun a h => List.mem_append.mpr ((List.mem_append.mp h).imp (sub a) id)⟩

/-- A join whose strands have completed is taken, unless it is undefined. -/
theorem joinRuns (going : m.ended = none) (look : m.strand? st.id = some st) (active : st.completed = false)
    (owes : st.pending = []) (mode : st.mode = .joining ids cells next) (free : waitingAtJoin m ids = none)
    (defined : ∀ why, stepStrand c env.unordered m st.id ≠ .stop (.stuck why)) :
    ∃ n, stepStrand c env.unordered m st.id = .next n [] := by
  refine Classical.byContradiction fun no => ?_
  cases red : reduceCells (m.emit st.id (ids.map EvKind.join)) st.id st.reach (ids.map fun i => (i, 0)) 0 cells with
  | error why =>
    apply defined why
    cases st
    dsimp only at look active owes mode red ⊢
    subst active owes mode
    unfold stepStrand
    simp only [going, look, exhausted_unordered, Bool.false_eq_true, ↓reduceIte, Strand.reach, free] at red ⊢
    simp only [red]
  | ok m₂ =>
    cases res : joinResults m₂ st.id st.reach ids with
    | error why =>
      apply defined why
      cases st
      dsimp only at look active owes mode red res ⊢
      subst active owes mode
      unfold stepStrand
      simp only [going, look, exhausted_unordered, Bool.false_eq_true, ↓reduceIte, Strand.reach, free] at red res ⊢
      simp only [red, res]
    | ok m₃ => exact no ⟨_, (FrameSites.joining_shape going look active owes mode).mpr
        ⟨m₂, m₃, free, red, res, rfl, rfl⟩⟩

end

/-! ## Two members beside each other -/

open Lineage HeldLive StrandTrace StrandOrder MemberBeside MemberObjects MemberStands MemberOutside

section
variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {R : CellDomain}
  {m n N m₁ m₂ : Machine P} {src : StepSource} {s t w v : StrandId} {k l : MemberKey} {x y : Strand P}
  {e e' : Event} {a a' : Access}

/-- The strand owes a step or waits at a join. -/
def Late (x : Strand P) : Prop :=
  x.pending ≠ [] ∨ x.pending = [] ∧ ∃ ids cells next, x.mode = .joining ids cells next

/-- A member runs a row unless it is late. -/
theorem rowOrLate (sound : Sound m x) (member : x.member = true) :
    Late x ∨ x.pending = [] ∧ x.mode = .run := by
  by_cases owes : x.pending = []
  · cases mode : x.mode with
    | run => exact .inr ⟨owes, rfl⟩
    | joining ids cells next => exact .inl (.inr ⟨owes, ids, cells, next, mode⟩)
    | host k d ws next p =>
      rw [(sound.host k d ws next p mode).2.2.2] at member
      cases member
    | atomic o h seen next =>
      rw [(sound.atomic o h seen next mode).1] at member
      cases member
  · exact .inl (.inl owes)

/-- A member's step is one of its strand and none of the host. -/
theorem strandSource (state : Lineage.State c env m m) (step : stepAt c env m src = some n)
    (live : src ≠ .terminate) (look : m.strand? src.concerns = some x) (member : x.member = true) :
    src = .strand src.concerns := by
  cases src with
  | terminate => exact absurd rfl live
  | strand s => rfl
  | host s =>
    exfalso
    have look : m.strand? s = some x := look
    simp only [stepAt] at step
    split at step <;> try contradiction
    unfold produceStep at step
    simp only [look] at step
    cases mode : x.mode with
    | host k d ws next p =>
      rw [((state.get look).host k d ws next p mode).2.2.2] at member
      cases member
    | _ => simp [mode] at step

/-- An access of a step, in the trace after it. -/
theorem accessOf (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m (.strand s) = some n)
    (look : m.strand? s = some x) (he : e ∈ stepEvents m n) (kind : e.kind = .access a) :
    e ∈ n.trace.toList ∧ e.strand = s ∧ s <+: e.origin := by
  rcases StepEvents.source step he with ⟨es, eo, _⟩ | ⟨_, v, other⟩
  · exact ⟨List.mem_of_mem_drop he, es, by rw [eo]; exact (ownerOf reach look).under⟩
  · rw [kind] at other
    cases other

theorem placed (mem : e ∈ n.trace.toList) : ∃ i : Nat, n.trace[i]? = some e := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem mem
  exact ⟨i, by rw [← Array.getElem?_toList]; exact hi⟩

/-- The root is a binding's or a named constant's, or that of the state of an
object that the statement of a third strand holds. -/
def Lives (m : Machine P) (s t : StrandId) (r : Root) : Prop :=
  r.ofNoObject ∨ ∃ i w h, r = .state i ∧ m.strand? w = some h ∧ w ≠ s ∧ w ≠ t ∧ HeldLive.Holds h i

theorem Lives.symm {r : Root} (h : Lives m s t r) : Lives m t s r :=
  h.imp_right fun ⟨i, w, h, eq, look, ns, nt, holds⟩ => ⟨i, w, h, eq, look, nt, ns, holds⟩

theorem Lives.plain {r : Root} (h : Lives m s t r) : r.isFrozen = false := by
  rcases h with free | ⟨_, _, _, rfl, _⟩
  · cases r <;> first | rfl | exact False.elim free
  · rfl

/-- No cleanup is due of a place under such a root while only the two strands
have stepped. -/
theorem Lives.stays {r : Root} (h : Lives m s t r) (good : MemberStands.Good c env N)
    (kept : ∀ w x, w ≠ s → w ≠ t → m.strand? w = some x → N.strand? w = some x) {p : Place}
    (root : p.root = r) : N.cleanupObject? p = none := by
  rcases h with free | ⟨i, w, h, rfl, look, ns, nt, holds⟩
  · cases r with
    | binding act name => simp [Machine.cleanupObject?, root]
    | constant name => simp [Machine.cleanupObject?, root]
    | state i => exact False.elim free
    | frozen i => exact False.elim free
    | word i => exact False.elim free
  · obtain ⟨ob, there, lives⟩ := good.all h (List.mem_of_find?_eq_some (kept w h ns nt look)) i holds
    simp [Machine.cleanupObject?, root, there, lives]

/-- Strands `s` and `t`, under two members of one taken site, are members
themselves, and each takes a step from `m`. -/
structure Pair (c : C) (env : Env) (J : Judges Q) (R : CellDomain) (m : Machine P)
    (w v s t : StrandId) (x y : Strand P) (k l : MemberKey) (m₁ m₂ : Machine P) : Prop where
  law : Law (P := P) c env.unordered J R
  reach : Reaches c env.unordered (Machine.start c) m
  running : m.ended = none
  siblings : Siblings m w v
  pre : w <+: s
  pre' : v <+: t
  look : m.strand? s = some x
  look' : m.strand? t = some y
  key : (s, k) ∈ m.members ∧ k.taken = true
  key' : (t, l) ∈ m.members ∧ l.taken = true
  member : x.member = true
  member' : y.member = true
  first : stepAt c env.unordered m (.strand s) = some m₁
  second : stepAt c env.unordered m (.strand t) = some m₂

namespace Pair

variable (A : Pair c env J R m w v s t x y k l m₁ m₂)
include A

theorem symm : Pair c env J R m v w t s y x l k m₂ m₁ :=
  ⟨A.law, A.reach, A.running, siblings_symm A.siblings, A.pre', A.pre, A.look', A.look, A.key', A.key, A.member',
    A.member, A.second, A.first⟩

omit A in
theorem live (s : StrandId) : StepSource.strand s ≠ .terminate := by
  intro h
  cases h

theorem disjoint {q : StrandId} (h : w <+: q) (h' : v <+: q) : False := by
  obtain ⟨k₀, l₀, hk, hl, taken, taken', origin, site, index⟩ := A.siblings
  obtain ⟨o, i, j, eq, eq', no⟩ := taken_edges A.reach hk hl taken taken' origin site index
  rw [eq] at h
  rw [eq'] at h'
  exact no (one_edge h h')

theorem ne : s ≠ t := fun eq => A.disjoint A.pre (eq ▸ A.pre')

theorem nonroot : t ≠ [] := by
  obtain ⟨k₀, l₀, hk, hl, taken, taken', origin, site, index⟩ := A.siblings
  obtain ⟨o, i, j, _, eq, _⟩ := taken_edges A.reach hk hl taken taken' origin site index
  intro nil
  have := A.pre'
  rw [nil, eq] at this
  have := List.prefix_nil.mp this
  simp at this

theorem active : x.completed = false := by
  obtain ⟨_, _, mv⟩ := moves A.reach A.first (live s)
  exact mv.adds.active _ _ rfl A.look

theorem reach₂ : Reaches c env.unordered (Machine.start c) m₂ := A.reach.tail A.second

theorem running₂ : m₂.ended = none := SerialMember.member_unended A.second A.look' A.member' A.nonroot

theorem kept {q : StrandId} {z : Strand P} (other : q ≠ t) (look : m.strand? q = some z) :
    m₂.strand? q = some z := by
  obtain ⟨_, _, mv⟩ := moves A.reach A.second (live t)
  exact mv.adds.kept _ _ other look

theorem state : Lineage.State c env.unordered m m := A.law.state A.reach A.running

/-- The other member's step leaves the bindings of each activation that began
under `s`. -/
theorem protects : Protected m m₂ s := by
  obtain ⟨V, den, facts⟩ := A.law.facts m₂ A.reach₂
  have running := A.running₂
  have keeps : Preserves c env.unordered m₂ := by
    apply preservesOfRows facts.faithful.stayLocal running
    intro a b t turn mode pending run
    exact turn.row facts.faithful.stayLocal facts.faithful.sites facts.permitted
      (Lineage.controls c env.unordered running) mode pending run
  have state := keeps.state ⟨A.reach, .step _ _ _ _ A.second (.refl _)⟩
  refine (keeps m m₂ (.strand t) A.reach A.second (.refl _) state).protect s ⟨x, A.look, A.active⟩ fun sub => ?_
  have pre : s <+: t := (ownerOf A.reach A.look').longest s ⟨x, A.look⟩ sub
  exact A.disjoint (Lineage.chain A.pre pre) A.pre'

/-- The copies of the strands that `s` joins stay as they were. -/
theorem copies {ids : List StrandId} {cells : List Cell} {next : P} (mode : x.mode = .joining ids cells next) :
    SameCopies (ids.map fun i => (i, 0)) m m₂ := by
  intro act ha i sub
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
  have sound := A.state.get A.look
  obtain ⟨_, i', edge⟩ := (sound.joining _ _ _ mode).1 j hj
  have under : s <+: j := by
    have pre := sound.owner.under
    rw [foundId A.look] at pre
    rw [edge]
    exact Lineage.chain pre ⟨[i'], rfl⟩
  have guard := A.protects (j, 0) under
  have same : m₂.store.get? ⟨(copyPlace (j, 0) i).root, sub⟩ = m.store.get? ⟨(copyPlace (j, 0) i).root, sub⟩ := by
    refine Classical.byContradiction fun ne => ?_
    rcases frameWrites C P c env.unordered m m₂ (.strand t) _ A.reach A.second ne with
      ⟨e, he, b, kind, _, over⟩ | ⟨act, name, root, changed⟩
    · have clear : b.place.overlaps (copyPlace (j, 0) i) = false := guard.2 e he b kind (copyName i)
      have root : b.place.root = (copyPlace (j, 0) i).root := by
        simp only [Place.overlaps, Place.covers, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at over
        rcases over with ⟨h, _⟩ | ⟨h, _⟩
        · exact h.symm
        · exact h
      have whole : b.place.overlaps (copyPlace (j, 0) i) = true := by
        unfold Place.overlaps Place.covers
        rw [root]
        simp [copyPlace, Place.binding]
      rw [clear] at whole
      cases whole
    · have root : Root.binding (j, 0) (copyName i) = .binding act name := root
      cases root
      exact changed guard.1
  exact same.symm

/-- The places the cells of a join of `s` reach are none of the copies'. -/
theorem away {ids : List StrandId} {cells : List Cell} {next : P} (mode : x.mode = .joining ids cells next) :
    ∀ d : CellPart, d.In cells → Away (ids.map fun i => (i, 0)) x.reach d := by
  rintro d ⟨cl, at_, of_⟩ act ha i eq
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
  have sound := A.state.get A.look
  obtain ⟨children, places⟩ := sound.joining _ _ _ mode
  obtain ⟨_, i', edge⟩ := children j hj
  have near : Lineage.Local x.origin cl.places.toPlace := places cl (List.mem_of_getElem? at_)
  have pre := (near.part of_.2.2).redirect sound.safe (j, 0) (copyName i) eq.symm
  rw [edge] at pre
  have le : (x.origin ++ [i']).length ≤ x.origin.length := pre.length_le
  rw [List.length_append, List.length_singleton] at le
  omega

/-- The strands `s` joins have the records they had. -/
theorem children {ids : List StrandId} {cells : List Cell} {next : P} (owes : x.pending = [])
    (mode : x.mode = .joining ids cells next) : ∀ j ∈ ids, m.strand? j = m₂.strand? j := by
  intro j hj
  obtain ⟨⟨z, hz⟩, _⟩ := ((A.state.get A.look).joining _ _ _ mode).1 j hj
  have other : j ≠ t := by
    intro eq
    subst eq
    have noted := (FrameStep.inv_reaches A.reach (FrameStep.inv_start c)).record
    have done := (joinsFirst noted A.first (live s) A.look owes
      (by rw [mode]; exact List.contains_iff_mem.mpr hj)).1 y A.look'
    rw [A.symm.active] at done
    cases done
  rw [hz, A.kept other hz]

/-- An owed step or a join of `s` is taken after the step of `t` as well, and
makes there every access it makes before it. -/
theorem repeats (defined : TakenMemberStepsDefined) (late : Late x) :
    ∃ N, stepAt c env.unordered m₂ (.strand s) = some N ∧
      ∀ e ∈ stepEvents m m₁, ∀ a, e.kind = .access a → ∃ e' ∈ stepEvents m₂ N, e'.kind = .access a := by
  obtain ⟨_, _, mv⟩ := moves A.reach A.second (live t)
  have active := A.active
  have running := A.running₂
  have look := A.kept A.ne A.look
  obtain ⟨V, den, facts⟩ := A.law.facts m₂ A.reach₂
  obtain ⟨V₀, den₀, facts₀⟩ := A.law.facts m A.reach
  have go := defined C P Q c env.unordered J V den R m₂ facts s k (mv.adds.members _ A.key.1) A.key.2
  have first : stepBy c env.unordered m s = some m₁ := A.first
  obtain ⟨n₁, e₁, raw⟩ := stepBy_next first
  have eq : m₁ = commit n₁ e₁ := ReplaySteps.commitOf first raw
  have core : ∃ n' e', stepStrand c env.unordered m₂ s = .next n' e' ∧ Effect.host ∉ e' ∧
      ∃ ws ws', Makes m n₁ ws ∧ Makes m₂ n' ws' ∧ ∀ a ∈ ws, a ∈ ws' := by
    rcases late with owes | ⟨owes, ids, cells, next, mode⟩
    · obtain ⟨q, rest, pend⟩ := List.exists_cons_of_ne_nil owes
      rw [stepStrand_pending (c := c) A.running A.look active (exhausted_unordered (e := env)) pend] at raw
      have there := stepStrand_pending (c := c) running look active (exhausted_unordered (e := env)) pend
      rw [there] at go
      obtain ⟨n', e', raw'⟩ := pendingRuns go
      have resources := (facts₀.resources m ⟨A.reach, .refl _⟩ x (List.mem_of_find?_eq_some A.look) A.member).2
      rw [pend] at resources
      obtain ⟨ws, f, f'⟩ := pendingAgain (fun o r is => by
        subst is
        exact resources.1) raw raw'
      exact ⟨n', e', there.trans raw', pendingFree raw', ws, ws, f, f', fun _ h => h⟩
    · have id : x.id = s := foundId A.look
      have raw : stepStrand c env.unordered m x.id = .next n₁ e₁ := by
        rw [id]
        exact raw
      have go : ∀ why, stepStrand c env.unordered m₂ x.id ≠ .stop (.stuck why) := by
        rw [id]
        exact go
      obtain ⟨_, _, free, _⟩ :=
        (FrameSites.joining_shape A.running (lookupSelf A.look) active owes mode).mp raw
      have same := A.children owes mode
      rw [FrameSites.waiting_alike same] at free
      obtain ⟨n', raw'⟩ := joinRuns running (lookupSelf look) active owes mode free go
      refine ⟨n', [], by rw [← id]; exact raw', List.not_mem_nil, ?_⟩
      exact joinAgain A.running running (lookupSelf A.look) (lookupSelf look) active owes mode (A.copies mode) (A.away mode)
        same
        raw raw'
  obtain ⟨n', e', raw', free, ws, ws', f, f', sub⟩ := core
  have turn : stepInTurn env.unordered m₂ s e' = true := turns free
  refine ⟨commit n' e', by simp only [stepAt, stepBy, raw', turn, ↓reduceIte], fun e he a kind => ?_⟩
  obtain ⟨_, es, trace, each⟩ := f (FrameStep.inv_reaches A.reach (FrameStep.inv_start c)).record
  obtain ⟨_, es', trace', each'⟩ := f' (FrameStep.inv_reaches A.reach₂ (FrameStep.inv_start c)).record
  rw [eq, LaunchAccesses.eventsOf (v := commit n₁ e₁) trace] at he
  obtain ⟨d, hd, dk⟩ := (each' a).mpr (sub a ((each a).mp ⟨e, he, kind⟩))
  exact ⟨d, by rw [LaunchAccesses.eventsOf (v := commit n' e') trace']; exact hd, dk⟩

/-- An owed step or a join of `s` and the step of `t` overlap only where both
read. -/
theorem lateApart (defined : TakenMemberStepsDefined) (late : Late x) (he : e ∈ stepEvents m m₁)
    (he' : e' ∈ stepEvents m m₂) (kind : e.kind = .access a) (kind' : e'.kind = .access a')
    (over : a.overlaps a' = true) (lives : Lives m s t a.place.root) :
    a.writes = false ∧ a'.writes = false := by
  obtain ⟨N, step, again⟩ := A.repeats defined late
  obtain ⟨d, hd, dk⟩ := again e he a kind
  have reachN := A.reach₂.tail step
  have keeps := keepsStep A.reach₂ step (live s)
  have before := keepsStep A.reach A.second (live t)
  obtain ⟨V, den, facts⟩ := A.law.facts N reachN
  obtain ⟨memd, sd, od⟩ := accessOf A.reach₂ step (A.kept A.ne A.look) hd dk
  obtain ⟨mem', se, oe⟩ := accessOf A.reach A.second A.look' he' kind'
  obtain ⟨i, hi⟩ := placed memd
  obtain ⟨j, hj⟩ := placed (keeps.trace.subset mem')
  obtain ⟨k₀, l₀, hk, hl, more⟩ := A.siblings
  obtain ⟨_, _, mv⟩ := moves A.reach₂ step (live s)
  have rest : ∀ q z, q ≠ s → q ≠ t → m.strand? q = some z → N.strand? q = some z :=
    fun q z ns nt look => mv.adds.kept _ _ ns (A.kept nt look)
  have good := A.law.good reachN
  exact siblingsApart facts hi hj (by rw [sd, se]; exact A.ne)
    ⟨k₀, l₀, keeps.members _ (before.members _ hk), keeps.members _ (before.members _ hl), more⟩
    (Lineage.chain A.pre od) (Lineage.chain A.pre' oe) dk kind' (noRelease hi dk (lives.stays good rest rfl))
    (noRelease hj kind' (lives.stays good rest (HandleOrder.roots_eq over).symm)) over lives.plain

/-- The steps of the two members overlap only where both read. -/
theorem apart (match' : MemberPrefixesMatch) (defined : TakenMemberStepsDefined) (he : e ∈ stepEvents m m₁)
    (he' : e' ∈ stepEvents m m₂) (kind : e.kind = .access a) (kind' : e'.kind = .access a')
    (over : a.overlaps a' = true) (lives : Lives m s t a.place.root) :
    a.writes = false ∧ a'.writes = false := by
  have back : a'.overlaps a = true := by
    simpa only [Access.overlaps, Place.overlaps, Bool.or_comm] using over
  rcases rowOrLate (A.state.get A.look) A.member with late | ⟨empty, mode⟩
  · exact A.lateApart defined late he he' kind kind' over lives
  · rcases rowOrLate (A.state.get A.look') A.member' with late | ⟨empty', mode'⟩
    · exact (A.symm.lateApart defined late he' he kind' kind back
        (by rw [← HandleOrder.roots_eq over]; exact lives.symm)).symm
    · have no : ¬ (a.writes = true ∨ a'.writes = true) := by
        intro writing
        obtain ⟨V, den, facts⟩ := A.law.facts m A.reach
        obtain ⟨V₁, den₁, facts₁⟩ := A.law.facts m₁ (A.reach.tail A.first)
        obtain ⟨k₀, l₀, hk, hl, taken, taken', origin, site, index⟩ := A.siblings
        have clear := MemberRowPairs.rowsApart match' facts facts₁ A.running
          ⟨A.look, ⟨k, A.key⟩, A.pre, A.active, empty, mode⟩
          ⟨A.look', ⟨l, A.key'⟩, A.pre', A.symm.active, empty', mode'⟩ hk hl taken taken' origin site index
          A.first A.second he he' kind kind' writing lives.plain
        have back : a'.place.overlaps a.place = true := back
        rw [clear] at back
        cases back
      exact ⟨Bool.eq_false_iff.mpr fun h => no (.inl h), Bool.eq_false_iff.mpr fun h => no (.inr h)⟩

end Pair

end

end MemberRepeat
end Kernel
