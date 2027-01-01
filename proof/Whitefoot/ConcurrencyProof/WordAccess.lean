module

public import Whitefoot.ConcurrencyProof.ChildEventsFine
public import Whitefoot.ConcurrencyProof.JoinWords
public import Whitefoot.ConcurrencyProof.StepKeeps
public import Whitefoot.ConcurrencyProof.StepSquare
public import Whitefoot.ConcurrencyProof.StorePut

/-! # The accesses a step makes at a one-word cell that holds nothing (#832)

A read or a claim of a one-word cell needs a value there, so a step makes
none at a word that holds nothing where it starts (`accesses`). What it may
make there is the write that creates the cell, by a strand that runs rows,
and the consumption at the end of the object's life.

`ReplaySides.controlEvents` gives the events of the controls that do not wait;
this file adds the controls that do, a guard's reads, a join and the host's
production.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel.WordAccess

open ReplaySides

variable {C P : Type} {u m n : Machine P} {s : StrandId} {w : ObjId} {run : Prop}

/-- An event that reads no part of the word of `w`, and writes one only where
`run` holds. -/
def Dry (w : ObjId) (run : Prop) (k : EvKind) : Prop :=
  ∀ x, k = .access x → x.place.root = .word w → x.kind ≠ .read ∧ (x.kind = .write → run)

theorem Dry.still {k : EvKind} (h : Still k) : Dry w run k := fun x e _ => absurd e (h.access x)

theorem Dry.calm (yes : run) {k : EvKind} (h : Calm k) : Dry w run k := by
  rintro x rfl _
  exact ⟨(quiet_access h).1, fun _ => yes⟩

/-- An access of another root. -/
theorem Dry.apart {x : Access} (h : x.place.root ≠ .word w) : Dry w run (.access x) := by
  rintro y e root
  cases e
  exact absurd root h

/-- A write that is no claim is admitted at no word. -/
theorem Dry.admitted {p : Place} {hs : List ObjId}
    (h : ({ kind := .write, place := p } : Access).admitted hs = true) :
    Dry w run (.access { kind := .write, place := p }) :=
  .apart (ChildEvents.admitted_write_not_object rfl rfl h).2

/-! ## The parts of a step -/

/-- The controls that wait, and the end of an atomic statement. -/
theorem controls {env : Env} {st : Strand P} {f : Frame P} {callers : List (Frame P)} {ctl : Control P}
    {accs : List Access} {eff es : List Effect} (yes : run)
    (ok : applyControl env m st f callers ctl accs eff = .next n es) : Adds (Dry w run) m n := by
  have quietly : ctl.waits = false → (∀ next, ctl ≠ .atomicEnd next) → Adds (Dry w run) m n :=
    fun calm no => (controlAdds calm no ok).mono fun _ => Dry.calm yes
  have h : Adds (Dry w run) m m := .refl m
  cases ctl with
  | start entry args dest next walk =>
    simp only [applyControl] at ok
    cases ok
    refine Adds.set (Adds.emit (Adds.counts ?_ _ _) fun k hk => ?_) _
    · exact Adds.same h rfl
    rcases List.mem_cons.mp hk with rfl | hk
    · exact fun _ e => nomatch e
    · exact .still (bindEvents_still _ _ k hk)
  | join next =>
    simp only [applyControl] at ok
    cases ok
    exact h.set _
  | joinOne dest next =>
    simp only [applyControl] at ok
    split at ok
    · cases ok
      exact h.set _
    · cases ok
  | close handle dest next =>
    simp only [applyControl] at ok
    split at ok
    · rename_i done
      cases ok
      simp only [Kernel.close] at done
      split at done <;> try contradiction
      refine Adds.set (Adds.trans (Adds.emit (Adds.store h _) fun k hk => ?_)
        ((Adds.endOne (.refl _) done).mono fun _ => Dry.calm yes)) _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · exact .calm yes rfl
      · exact fun _ e => nomatch e
    · cases ok
  | atomicBegin k hd next =>
    simp only [applyControl] at ok
    split at ok
    · cases ok
    · split at ok
      · rename_i began
        cases ok
        refine Adds.set (beginStatements_keeps (R := fun u => Adds (Dry w run) _ u) (fun _ kept one => ?_) h began) _
        simp only [beginStatement] at one
        repeat' split at one
        all_goals first
          | contradiction
          | (cases one
             refine Adds.emit (kept.obj _ _) fun k hk => ?_
             rw [List.mem_singleton.mp hk]
             exact fun _ e => nomatch e)
      · cases ok
  | atomicEnd next =>
    simp only [applyControl] at ok
    split at ok
    · rename_i done
      cases ok
      have each : ∀ {os : List ObjId} {m n : Machine P} {ps : List Pending},
          completeStatement m st.id os = .ok (n, ps) → Adds (Dry w run) m n := by
        intro os
        induction os with
        | nil =>
          intro m n ps ok
          cases ok
          exact .refl _
        | cons o os ih =>
          intro m n ps ok
          rw [completeStatement] at ok
          split at ok <;> try contradiction
          rename_i first
          split at ok <;> try contradiction
          rename_i rest
          cases ok
          refine Adds.trans (Adds.trans (Adds.emit (.refl m) fun k hk => ?_)
            ((Adds.endOne (.refl _) first).mono fun _ => Dry.calm yes)) (ih rest)
          rw [List.mem_singleton.mp hk]
          exact fun _ e => nomatch e
      exact (each done).set _
    · cases ok
  | host fn args waits dest writes next =>
    cases waits with
    | false => exact quietly rfl fun _ e => nomatch e
    | true =>
      simp only [applyControl, ↓reduceIte] at ok
      split at ok
      · cases ok
      · cases ok
        refine Adds.set (Adds.emit (h.counts _ _) fun k hk => ?_) _
        rw [List.mem_singleton.mp hk]
        exact fun _ e => nomatch e
  | endExecution fn args status dest =>
    simp only [applyControl] at ok
    split at ok
    · cases ok
    · cases ok
      refine Adds.counts (Adds.emit (h.finish _) fun k hk => ?_) _ _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> exact fun _ e => nomatch e
  | _ => exact quietly rfl fun _ e => nomatch e

/-- A guard's test reads no word. -/
theorem test_plain {hs : List ObjId} (t : Test) : ∀ {s : Store} {acc out : List Access} {v : Bool},
    evalTest hs t s acc = .ok (v, out) → (∀ x ∈ acc, x.place.root ≠ .word w) →
    ∀ x ∈ out, x.place.root ≠ .word w := by
  induction t with
  | read p k ih =>
    intro s acc out v ok prior
    obtain ⟨plain, _, h, _, ok⟩ := StepSquare.test_read ok
    refine ih h ok fun x hx => ?_
    rcases List.mem_append.mp hx with hx | hx
    · exact prior x hx
    · rw [List.mem_singleton.mp hx]
      exact plain w
  | result b =>
    intro s acc out v ok prior
    simp only [evalTest, Except.ok.injEq, Prod.mk.injEq] at ok
    rw [← ok.2]
    exact prior
  | outside why =>
    intro s acc out v ok
    simp only [evalTest] at ok
    cases ok

/-- A guard reads a word that holds a value. -/
theorem statement {st : Strand P} {k : ObjId} {hd : Atomic} {seen : List (Held × Nat)} {next : P}
    {es : List Effect} (empty : m.store.root? (.word w) = none)
    (ok : atomicStep m st k hd seen next = .next n es) : Adds (Dry w run) m n := by
  have h : Adds (Dry w run) m m := .refl m
  simp only [atomicStep] at ok
  split at ok
  · rename_i p _
    split at ok
    · rename_i get
      cases ok
      refine Adds.set (h.emit fun k hk => ?_) _
      rw [List.mem_singleton.mp hk]
      refine .apart fun root => ?_
      have root : p.root = .word w := root
      have gone : m.store.get? p = none := FrameStep.get?_of_root?_none (by rw [root]; exact empty)
      rw [gone] at get
      cases get
    · cases ok
  · split at ok
    · cases ok
    · split at ok
      · cases ok
      · rename_i reads tested
        cases ok
        refine Adds.set (h.emit fun k hk => ?_) _
        rcases List.mem_append.mp hk with hk | hk
        · obtain ⟨_, _, _, rfl⟩ := Atomic.effects_of hk
          exact fun _ e => nomatch e
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
          exact .apart (test_plain _ tested (fun _ h => by cases h) x hx)
      · split at ok
        · cases ok
          exact h.set _
        · cases ok

/-- Machine `m`, built from `u`, has read no part of the word, which still
holds nothing. -/
def Bare (w : ObjId) (run : Prop) (u m : Machine P) : Prop :=
  Adds (Dry w run) u m ∧ m.store.root? (.word w) = none

theorem Bare.emit (h : Bare w run u m) (s : StrandId) {ks : List EvKind} (hk : ∀ k ∈ ks, Dry w run k) :
    Bare w run u (m.emit s ks) :=
  ⟨h.1.emit hk, by rw [Machine.emit_store]; exact h.2⟩

theorem Bare.write {hs : List ObjId} {p : Place} {v : Held} (h : Bare w run u m)
    (ok : lifecycleWrite m s hs p v = .ok n) : Bare w run u n := by
  refine ⟨h.1.write ok (fun _ => Dry.still) fun adm => .admitted adm, ?_⟩
  simp only [lifecycleWrite] at ok
  split at ok
  · rename_i t hd put
    cases ok
    simp only [Access.defined, Bool.and_eq_true] at hd
    have ne : Root.word w ≠ p.root := fun e =>
      (ChildEvents.admitted_write_not_object (a := { kind := .write, place := p }) rfl rfl
        hd.2).2 e.symm
    rw [Machine.emit_store]
    exact (StorePut.putOther (q := ⟨.word w, []⟩) put ne).trans h.2
  · cases ok

theorem Bare.reduce {r : StrandReach} {acts : List ActId} {cl : CellPart} (h : Bare w run u m)
    (ok : reduceCell m s r acts cl = .ok n) : Bare w run u n := by
  have reads : ∀ k ∈ acts.map fun a => EvKind.access { kind := .read, place := cl.copy a }, Dry w run k := by
    intro k hk
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hk
    exact .apart fun root => nomatch root
  simp only [reduceCell] at ok
  split at ok
  · split at ok
    · rename_i get
      split at ok
      · cases ok
      · refine (h.emit s fun k hk => ?_).write ok
        rcases List.mem_cons.mp hk with rfl | hk
        · refine .apart fun root => ?_
          have root : (cl.cell.redirectBy r.redirect).root = .word w := root
          have gone : m.store.get? (cl.cell.redirectBy r.redirect) = none :=
            FrameStep.get?_of_root?_none (by rw [root]; exact h.2)
          rw [gone] at get
          cases get
        · exact reads k hk
    · cases ok
  · split at ok
    · exact (h.emit s reads).write ok
    · cases ok
      exact h.emit s reads

theorem Bare.reduceAll {r : StrandReach} {acts : List ActId} {cells : List Cell} {m n : Machine P} {i : Nat}
    (h : Bare w run u m) (ok : reduceCells m s r acts i cells = .ok n) : Bare w run u n :=
  reduceCells_keeps (R := Bare w run u) ok
    (fun ks reads => h.emit s fun k hk => by
      obtain ⟨_, _, _, rfl⟩ := reads k hk
      exact .apart fun root => nomatch root)
    (fun _ _ _ _ g first => g.reduce first)

theorem Bare.results {r : StrandReach} : ∀ {ids : List StrandId} {m n : Machine P},
    Bare w run u m → joinResults m s r ids = .ok n → Bare w run u n
  | [], _, _, h, ok => by
    cases ok
    exact h
  | i :: is, m, n, h, ok => by
    rw [joinResults] at ok
    repeat' split at ok
    all_goals first
      | (cases ok; done)
      | exact Bare.results h ok
      | (rename_i _ hw; exact Bare.results (h.write hw) ok)

/-! ## A step -/

/-- A step of strand `s`. -/
theorem own [Code C P] {c : C} {env : Env} {es : List Effect} {st : Strand P} (hs : m.strand? s = some st)
    (yes : st.mode = .run → run) (owes : st.pending ≠ [] → st.mode = .run)
    (empty : m.store.root? (.word w) = none) (raw : stepStrand c env m s = .next n es) :
    Adds (Dry w run) m n := by
  obtain ⟨hend, ⟨x, look, active⟩, room⟩ := stepStrand_next_shape raw
  obtain rfl : st = x := Option.some.inj (hs.symm.trans look)
  have h : Adds (Dry w run) m m := .refl m
  cases hp : st.pending with
  | cons p rest =>
    rw [stepStrand_pending hend look active room hp] at raw
    exact (pendingAdds raw).mono fun _ => Dry.calm (yes (owes (by rw [hp]; simp)))
  | nil =>
    cases hm : st.mode with
    | run =>
      rw [stepStrand_row hend look active room hp hm] at raw
      unfold rowStep at raw
      split at raw
      · cases raw
      · rename_i f callers frames
        split at raw
        · cases raw
        · rename_i store evs ctl row
          refine Adds.trans (Adds.claims (Adds.emit (h.store store) fun k hk => ?_) _) (controls (yes hm) raw)
          rcases List.mem_append.mp hk with hk | hk
          case inr =>
            obtain ⟨b, _, rfl⟩ := List.mem_map.mp hk
            exact fun _ e => nomatch e
          obtain ⟨ev, hev, rfl⟩ := List.mem_map.mp hk
          cases ev with
          | access a v =>
            exact .apart (ObjectPlaces.rowNone (o := w) (r := .word w) (Or.inl (Or.inr rfl)) _
              (fun _ h => by cases h) _ row empty (fun x hx => by simp [RowEvent.accesses] at hx) a
              (List.mem_filterMap.mpr ⟨_, hev, rfl⟩))
          | refBind r ts base => exact fun _ e => nomatch e
    | atomic k hd seen next =>
      refine statement (es := es) (st := { st with steps := st.steps + 1 }) (k := k) (hd := hd) (seen := seen)
        (next := next) empty ?_
      rw [← raw]
      simp only [stepStrand, hend, look, active, room, hp, hm, Bool.false_eq_true, ↓reduceIte]
    | host k dest writes next produced =>
      simp only [stepStrand, hend, look, active, room, hp, hm, Bool.false_eq_true, ↓reduceIte] at raw
      split at raw
      · cases raw
      · split at raw
        · rename_i hw
          cases raw
          refine Adds.set (Adds.write (h.emit fun k hk => ?_) hw (fun _ => Dry.still) fun adm => .admitted adm) _
          rw [List.mem_singleton.mp hk]
          exact fun _ e => nomatch e
        · cases raw
    | joining ids cells next =>
      simp only [stepStrand, hend, look, active, room, hp, hm, Bool.false_eq_true, ↓reduceIte] at raw
      split at raw
      · cases raw
      split at raw <;> try contradiction
      rename_i first
      split at raw <;> try contradiction
      rename_i second
      cases raw
      have bare : Bare w run m m := ⟨h, empty⟩
      have joins : ∀ k ∈ ids.map EvKind.join, Dry w run k := by
        intro k hk
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hk
        exact fun _ e => nomatch e
      have after := (((bare.emit s joins).reduceAll first).results second).1
      refine Adds.set ?_ _
      refine Adds.same (after.emit (s := s) (ks := (ids.map fun i => ((i, 0) : ActId)).flatMap (activationEnd _))
        fun k hk => ?_) rfl
      obtain ⟨act, _, hk⟩ := List.mem_flatMap.mp hk
      exact .still (activationEnd_still _ _ k hk)

/-- The host's production. -/
theorem produced {env : Env} (ok : produceStep env m s = some n) : Adds (Dry w run) m n := by
  unfold produceStep at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i b made
  unfold produce at made
  generalize hpairs : writePairs _ _ _ _ = result at made
  cases result with
  | error => contradiction
  | ok u =>
    change (Except.ok (u.markHost m.trace.size) : Except String (Machine P)) = .ok b at made
    cases made
    cases ok
    obtain ⟨new, tr, each⟩ : Adds (Dry w run) m u := by
      refine Adds.writes (Adds.emit (.refl m) fun k hk => ?_) hpairs (fun _ => Dry.still)
        fun _ _ adm => .admitted adm
      rw [List.mem_singleton.mp hk]
      exact fun _ e => nomatch e
    refine ⟨_, Machine.markHost_append tr, fun e he => ?_⟩
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact each e' he'

/-- A step reads no part of a word that holds nothing where it starts, and
writes one only as a strand that runs rows. -/
theorem accesses [Code C P] {c : C} {env : Env} {src : StepSource} (reach : Reaches c env (Machine.start c) m)
    (step : stepAt c env m src = some n) (empty : m.store.root? (.word w) = none) :
    ∀ e ∈ stepEvents m n, ∀ x, e.kind = .access x → x.place.root = .word w → x.kind ≠ .read ∧
      (x.kind = .write → ∃ s st, src = .strand s ∧ m.strand? s = some st ∧ st.mode = .run) := by
  suffices adds : Adds (Dry w (∃ s st, src = .strand s ∧ m.strand? s = some st ∧ st.mode = .run)) m n by
    obtain ⟨new, tr, each⟩ := adds
    rw [StepCounts.stepEvents_append tr]
    exact fun e he x k => each e he x k
  cases src with
  | strand s =>
    obtain ⟨b, es, raw⟩ := stepBy_next (step : stepBy c env m s = some n)
    obtain ⟨_, ⟨st, look, _⟩, _⟩ := stepStrand_next_shape raw
    rw [ReplaySteps.commitOf step raw]
    exact (own look (fun hm => ⟨s, st, rfl, look, hm⟩) (StepKeeps.owesRuns reach look) empty raw).same rfl
  | host s =>
    simp only [stepAt] at step
    split at step
    · exact produced step
    · cases step
  | terminate =>
    simp only [stepAt] at step
    split at step
    · obtain ⟨_, tr, _⟩ := StepCounts.terminated
        (FrameStep.inv_reaches reach (FrameStep.inv_start c)).record step
      refine ⟨_, tr, fun e he => ?_⟩
      rw [List.mem_singleton.mp he]
      exact fun _ e => nomatch e
    · cases step

end Kernel.WordAccess
