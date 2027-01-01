module

public import Whitefoot.CallProof.InputReach
public import Whitefoot.ConcurrencyProof.CopiesUnnamed
public import Whitefoot.OwnProofs.Common

/-! # Where the references that a step stores come from

Of all the machine's operations only a row, or the arguments that a row passes,
can store a reference. Results, host values, initial copies and reductions are
values. `own` and `produced` follow every operation for a property of the
values at some roots, and `fed` states what they leave: a new reference is one
that the row recorded, or passed to an activation that the step begins.

Nothing here formalizes a sentence of the specification: it is proof machinery
for the operands of installed members.
-/

@[expose] public section


namespace Kernel.CallProof.InputReach

namespace StepValues

open FrameStep StepWalk ReadyArrivalsProof FrameReach

variable {P : Type} {m n : Machine P} {s t : Store}

/-- No value that `V` picks at a root of a store holds a reference. -/
def Free (V : Root → Held → Prop) (s : Store) : Prop := ∀ R h, V R h → s.root? R = some h → h.places = []

abbrev Good (V : Root → Held → Prop) (m : Machine P) : Prop := Free V m.store

/-- `V` picks nothing under a plain name. -/
def Apart (V : Root → Held → Prop) : Prop := ∀ act n v, PlainName n → ¬ V (.binding act n) v

variable {V : Root → Held → Prop}

theorem Free.quiet {W : Held → Prop} (h : Free V s) (q : Quiet W s t) (ok : ∀ v, W v → v.places = []) : Free V t := by
  intro R v copy found
  refine Classical.byContradiction fun ne => ?_
  rcases q.refs R v found ne with old | new
  · exact ne (h R v copy old)
  · exact ne (ok v new)

theorem Free.drops (h : Free V s) (acts : List ActId) : Free V (acts.foldl Store.dropActivation s) :=
  fun R v copy found => h R v copy (drops_root acts s found)

theorem bind_named {args : List (String × Held)} {act : ActId} {r : Root} {h : Held}
    (found : (bindArgs s act args).root? r = some h) :
    s.root? r = some h ∨ ∃ d ∈ args, r = .binding act d.1 ∧ d.2 = h := by
  suffices ∀ (l : List (String × Held)) (u : Store),
      (l.foldl (fun s d => s.setRoot (.binding act d.1) (some d.2)) u).root? r = some h →
      u.root? r = some h ∨ ∃ d ∈ l, r = .binding act d.1 ∧ d.2 = h from
    this args (s.beginActivation act) found
  intro l
  induction l with
  | nil => exact fun _ h => .inl h
  | cons d ds ih =>
    intro u at'
    rcases ih _ at' with old | ⟨x, hx, e, he⟩
    · by_cases e : r = .binding act d.1
      · rw [e, Store.root?_setRoot_self] at old
        cases old
        exact .inr ⟨d, List.mem_cons_self, e, rfl⟩
      · rw [Store.root?_setRoot_other _ _ e] at old
        exact .inl old
    · exact .inr ⟨x, List.mem_cons_of_mem _ hx, e, he⟩

/-- Arguments that store no reference that `V` picks. -/
def Args (V : Root → Held → Prop) (args : List (String × Held)) : Prop :=
  ∀ a ∈ args, (∀ act, ¬ V (.binding act a.1) a.2) ∨ a.2.places = []

theorem Free.bind (h : Free V s) {act : ActId} {args : List (String × Held)} (ok : Args V args) :
    Free V (bindArgs s act args) := by
  intro R v copy found
  rcases bind_named found with old | ⟨a, mem, root, rfl⟩
  · exact h R v copy old
  · rcases ok a mem with apart | none_
    · exact (apart act (root ▸ copy)).elim
    · exact none_

theorem args_of (apart : Apart V) {args : List (String × Held)}
    (h : (args.all fun a => !a.1.startsWith copyPrefix) = true) : Args V args := by
  intro a mem
  have plain : (!a.1.startsWith copyPrefix) = true := List.all_eq_true.mp h a mem
  refine .inl fun act => apart act _ _ ?_
  cases reserved : a.1.startsWith copyPrefix with
  | false => exact reserved
  | true =>
    rw [reserved] at plain
    cases plain

private theorem wrote {y : StrandId} {hs : List ObjId} {p : Place} {v : Held} (h : Good V m)
    (ok : lifecycleWrite m y hs p v = .ok n) (value : v.targets = none) : Good V n :=
  Free.quiet h (.ofWrite ok) (by intro _ e; subst e; exact value_places value)

private theorem pairs {y : StrandId} {hs : List ObjId} {ws : List (Place × Held)} (h : Good V m)
    (ok : writePairs m y hs ws = .ok n) (values : ∀ v, (∃ p, (p, v) ∈ ws) → v.targets = none) : Good V n :=
  Free.quiet h (.ofPairs ok) fun v mem => value_places (values v mem)

private theorem still (h : Good V m) (q : Still m.store n.store) : Good V n := Free.quiet h q fun _ no => no.elim

private theorem finish (h : Good V m) (e : Option (List Held)) : Good V ({ m with ended := e } : Machine P) := h

private theorem emit (h : Good V m) (y : StrandId) (ks : List EvKind) : Good V (m.emit y ks) := by
  show Free V (m.emit y ks).store
  rw [Machine.emit_store]
  exact h

private theorem counted (h : Good V m) (o : StrandId) (k : Counts) : Good V (m.setCounts o k) := h

private theorem noted (h : Good V m) (o : StrandId) (site : Nat) (pt : P) : Good V (m.noteLaunch o site pt) := h

private theorem set (h : Good V m) (y : Strand P) : Good V (m.setStrand y) := h

private theorem initial {cells : List Cell} :
    Args V (((List.range cells.length).zip cells).filterMap
      (fun (i, cl) => cl.initialCopy.map fun h => (copyName i, h))) := by
  intro a ha
  obtain ⟨⟨i, cl⟩, _, e⟩ := List.mem_filterMap.mp ha
  obtain ⟨h, first, rfl⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨v, rfl⟩ := Cell.initial_owned first
  exact .inr (owned_places v)

private theorem launch (s o : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach) :
    ∀ (entries : List (P × List (String × Held))) (i : Nat) (m : Machine P), Good V m →
      (∀ e ∈ entries, Args V e.2) → Good V (startMembers m s o site cells r i entries).1
  | [], _, _, h, _ => h
  | (entry, args) :: rest, i, m, h, good => by
    rw [startMembers_cons]
    refine launch s o site cells r rest (i + 1) _ ?_ fun e he => good e (List.mem_cons_of_mem _ he)
    unfold startNext
    refine emit ?_ _ _
    unfold startBase
    refine Free.bind h fun a ha => ?_
    rcases List.mem_append.mp ha with ha | ha
    · exact good _ List.mem_cons_self a ha
    · exact initial a ha

private theorem inOrder (o : StrandId) (site : Nat) :
    ∀ (entries : List (P × List (String × Held))) (i : Nat) (m : Machine P), Good V m →
      (∀ e ∈ entries, Args V e.2) → Good V (inOrderMembers m o site i entries).1
  | [], _, _, h, _ => h
  | (entry, args) :: rest, i, m, h, good => by
    rw [inOrderMembers_cons]
    refine inOrder o site rest (i + 1) (inOrderNext m o site i args) ?_
      fun e he => good e (List.mem_cons_of_mem _ he)
    unfold inOrderNext
    exact Free.bind h (good _ List.mem_cons_self)

private theorem returned {ds : List Place} {results : List Owned} {b : Bool} :
    ∀ v, (∃ p, (p, v) ∈ if b = true then ds.zip (results.map Held.owned) else []) → v.targets = none := by
  rintro v ⟨p, mem⟩
  split at mem
  · obtain ⟨w, _, rfl⟩ := List.mem_map.mp (List.of_mem_zip mem).2
    rfl
  · cases mem

private theorem ended (h : Good V m) (s : StrandId) (act : ActId) : Good V (m.lastReturn s act) := by
  show Free V (m.lastReturn s act).store
  rw [Machine.lastReturn_store]
  split
  · exact h
  · exact Free.drops h [act]

private theorem supplied {env : Env} {o : StrandId} {k : Nat} {writes : List Place} {reached : Place → Place}
    (h : env.inputs.hostValues o k writes = true) : (env.inputs.hostOutcome o k).targets = none ∧
      ∀ v, (∃ p, (p, v) ∈ (writes.map reached).zip (env.inputs.hostWrites o k)) → v.targets = none := by
  unfold Inputs.hostValues at h
  obtain ⟨outcome, given⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨Option.isNone_iff_eq_none.mp outcome, ?_⟩
  rintro v ⟨p, mem⟩
  rw [List.zip_map_left] at mem
  obtain ⟨⟨q, w⟩, hw, eq⟩ := List.mem_map.mp mem
  cases eq
  exact Option.isNone_iff_eq_none.mp (List.all_eq_true.mp given _ hw)

private theorem control {env : Env} {st : Strand P} {f : Frame P} {callers : List (Frame P)} {ctl : Control P}
    {accs : List Access} {eff e : List Effect} (h : applyControl env m st f callers ctl accs eff = .next n e)
    (hm : Good V m) (apart : Apart V) (names : ctl.outsideCopies = true) (given : ctl.receivesValue env m f.origin = true) : Good V n := by
  have names := (Bool.and_eq_true_iff.mp names).2
  cases ctl with
  | goto next =>
    simp only [applyControl] at h
    cases h
    exact set hm _
  | call entry args dests resume =>
    simp only [applyControl] at h
    cases h
    refine set (counted (emit ?_ _ _) _ _) _
    exact Free.bind hm (args_of apart names)
  | ret results =>
    cases callers <;> simp only [applyControl] at h
    all_goals repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h
         exact emit (finish hm _) _ _)
      | (cases h
         exact set (wrote hm (by assumption) rfl) _)
      | (cases h
         refine set (pairs (m := Machine.dropActivation (m.emit st.id (activationEnd m f.act)) f.act) ?_
           (by assumption) (by
             rintro v ⟨p, mem⟩
             first
               | exact returned v ⟨p, mem⟩
               | (obtain ⟨w, _, rfl⟩ := List.mem_map.mp (List.of_mem_zip mem).2
                  rfl)
               | cases mem)) _
         exact Free.drops (emit hm _ _) [f.act])
      | (cases h
         exact set (ended hm _ _) _)
  | tail entry args rel =>
    simp only [applyControl] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h
         refine set (counted (emit ?_ _ _) _ _) _
         exact Free.bind hm (args_of apart names))
  | start entry args dest next walk =>
    simp only [applyControl] at h
    cases h
    refine set (emit (counted ?_ _ _) _ _) _
    exact Free.bind hm (args_of apart names)
  | join next =>
    simp only [applyControl] at h
    cases h
    exact set hm _
  | joinOne dest next =>
    simp only [applyControl] at h
    split at h
    · cases h
      exact set hm _
    · cases h
  | overlap members cells next =>
    have good : ∀ e ∈ members, Args V e.2 := fun e he => args_of apart (List.all_eq_true.mp names e he)
    simp only [applyControl] at h
    split at h
    · cases h
      exact set (noted (launch _ _ _ _ _ members 0 _ (counted hm _ _) good) _ _ _) _
    · cases h
      exact set (noted (emit (inOrder _ _ members 0 _ (counted hm _ _) good) _ _) _ _ _) _
  | create kind walk v dest next =>
    simp only [applyControl] at h
    split at h
    · cases h
      exact set (counted (still hm (.ofCreate (by assumption))) _ _) _
    · cases h
  | share o dest next =>
    simp only [applyControl] at h
    split at h
    · cases h
      exact set (still hm (.ofShare (by assumption))) _
    · cases h
  | close handle dest next =>
    simp only [applyControl] at h
    split at h
    · cases h
      exact set (still hm (.ofClose (by assumption))) _
    · cases h
  | scopeExit ends rel next =>
    simp only [applyControl] at h
    split at h
    · cases h
      refine set ?_ _
      split
      · exact hm
      · exact emit hm _ _
    · cases h
  | atomicBegin target header next =>
    simp only [applyControl] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h
         exact set (still hm (.ofBegins (by assumption))) _)
  | atomicEnd next =>
    simp only [applyControl] at h
    split at h
    · cases h
      exact set (still hm (.ofComplete (by assumption))) _
    · cases h
  | host fn args waits dest writes next =>
    simp only [applyControl] at h
    split at h
    · split at h
      · cases h
      · cases h
        refine set ?_ _
        exact emit (counted hm _ _) _ _
    · rename_i now
      have now : waits = false := by simpa using now
      subst now
      obtain ⟨outcome, values⟩ := supplied (reached := st.reached) given
      split at h
      · cases h
      · rename_i written
        split at h
        · rename_i stored
          cases h
          exact set (wrote (pairs (emit (counted hm _ _) _ _) written values) stored outcome) _
        · cases h
  | input dest next =>
    simp only [applyControl] at h
    split at h
    · cases h
      exact set (counted (wrote hm (by assumption) (Option.isNone_iff_eq_none.mp given)) _ _) _
    · cases h
  | endExecution fn args status dest =>
    simp only [applyControl] at h
    split at h
    · cases h
    · cases h
      exact counted (emit (finish hm _) _ _) _ _

private theorem owed {st : Strand P} {p : Pending} {e : List Effect} (h : pendingStep m st p = .next n e)
    (hm : Good V m) (plain : ∀ r h, m.store.root? r = some h → h.places ≠ [] → ∃ a i, r = .binding a i) : Good V n := by
  cases p with
  | release q walk =>
    simp only [pendingStep] at h
    split at h
    · cases h
      exact set (still hm (.ofRelease (by assumption))) _
    · cases h
  | endOfLife o r =>
    simp only [pendingStep] at h
    split at h
    · cases h
      refine set (Free.quiet hm (.ofLife (by assumption)) ?_) _
      rintro v ⟨k, root⟩
      refine Classical.byContradiction fun ne => ?_
      obtain ⟨a, i, eq⟩ := plain _ _ root ne
      cases k <;> cases eq
    · cases h
  | drop act =>
    simp only [pendingStep] at h
    split at h
    · cases h
    · cases h
      refine set ?_ _
      exact Free.drops (emit hm _ _) [act]

private theorem joined {r : StrandReach} {y : StrandId} {ids : List StrandId} (hm : Good V m)
    (results : ∀ z ∈ m.strands, ∀ v, z.result = some v → v.targets = none)
    (h : joinResults m y r ids = .ok n) : Good V n := by
  refine Free.quiet hm (.ofResults h) ?_
  rintro v ⟨i, _, x, hx, eq⟩
  exact value_places (results x (List.mem_of_find?_eq_some hx) v eq)

/-- A row stores a reference only where it records one, with the places it
names. -/
theorem row_recorded {r : StrandReach} {row : Row P} {s t s₀ : Store} {acc evs : List RowEvent}
    {ctl : Control P} {a : ActId} (valid : evs.all (RowEvent.validOrigin s₀ a) = true)
    (run : execRow r row s acc = .ok t evs ctl) :
    (∀ e ∈ acc, e ∈ evs) ∧ ∀ q h, t.root? q = some h → h.places ≠ [] →
      s.root? q = some h ∨ ∃ ts b, RowEvent.refBind q ts b ∈ evs ∧ h.places = ts ++ b.places := by
  induction row generalizing s acc with
  | read p k ih =>
    simp only [execRow] at run
    split at run
    · obtain ⟨mem, post⟩ := ih _ run
      exact ⟨fun e he => mem e (List.mem_append_left _ he), post⟩
    · cases run
  | consume p k mark ih =>
    simp only [execRow] at run
    split at run
    · rename_i v u _ _ hp
      obtain ⟨mem, post⟩ := ih v run
      refine ⟨fun e he => mem e (List.mem_append_left _ he), fun q h found ne => ?_⟩
      rcases post q h found ne with old | new
      · rcases put_root hp old ne with was | ⟨_, e, _⟩
        · exact .inl was
        · cases e
      · exact .inr new
    · cases run
  | write p v next ih =>
    simp only [execRow] at run
    split at run
    · rename_i u _ hp
      obtain ⟨mem, post⟩ := ih run
      refine ⟨fun e he => mem e (List.mem_append_left _ he), fun q h found ne => ?_⟩
      rcases post q h found ne with old | new
      · rcases put_root hp old ne with was | ⟨root, e, path⟩
        · exact .inl was
        · cases e
          cases ht : v.targets with
          | none => exact absurd (value_places ht) ne
          | some ts =>
            have bind := mem (.refBind (p.redirectBy r.redirect).root ts v.support)
              (List.mem_append_right _ (by simp [RowEvent.ofWrite, path, ht]))
            rw [← root] at bind
            exact .inr ⟨ts, v.support, bind, by unfold Held.places; rw [ht]; rfl⟩
      · exact .inr new
    · cases run
  | claim p update k ih =>
    simp only [execRow] at run
    split at run
    · rename_i old _ _
      split at run
      · obtain ⟨mem, post⟩ := ih old run
        exact ⟨fun e he => mem e (List.mem_append_left _ he), post⟩
      · rename_i new _
        split at run
        · rename_i u hp
          obtain ⟨mem, post⟩ := ih old run
          refine ⟨fun e he => mem e (List.mem_append_left _ he), fun q h found ne => ?_⟩
          rcases post q h found ne with prior | next
          · rcases put_root hp prior ne with was | ⟨_, e, _⟩
            · exact .inl was
            · cases e
              have v := List.all_eq_true.mp valid _ (mem _ (List.mem_append_right _ List.mem_cons_self))
              cases new with
              | owned w => exact absurd (owned_places w) ne
              | _ => simp [RowEvent.validOrigin] at v
          · exact .inr next
        · cases run
    · cases run
  | outside => cases run
  | finish =>
    simp only [execRow, RowResult.ok.injEq] at run
    obtain ⟨rfl, rfl, rfl⟩ := run
    exact ⟨fun _ h => h, fun _ _ h _ => .inl h⟩

private theorem receives_counts {env : Env} {m m' : Machine P} {o : StrandId} (same : m'.counts o = m.counts o)
    (ctl : Control P) : ctl.receivesValue env m' o = ctl.receivesValue env m o := by
  unfold Control.receivesValue
  rw [same]

variable {C : Type} [Code C P] {c : C} {env : Env}

/-- What a step of a strand keeps where the store that its row leaves has it. -/
theorem own {s : StrandId} {e : List Effect}
    (given : ∀ (st : Strand P) (f : Frame P) (callers : List (Frame P)) (s' : Store) (evs : List RowEvent)
      (ctl : Control P), m.strand? s = some st → st.mode = .run → st.pending = [] → st.frames = f :: callers →
      execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok s' evs ctl →
      Apart V ∧ ctl.receivesValue env m f.origin = true ∧ ctl.outsideCopies = true ∧ Free V s')
    (plain : ∀ r h, m.store.root? r = some h → h.places ≠ [] → ∃ a i, r = .binding a i)
    (results : ∀ z ∈ m.strands, ∀ v, z.result = some v → v.targets = none)
    (host : ∀ z ∈ m.strands, HostValue z)
    (h : stepStrand c env m s = .next n e) (hm : Good V m) : Good V n := by
  obtain ⟨live, ⟨st, hs, active⟩, room⟩ := stepStrand_next_shape h
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  simp only [stepStrand, live, hs, active, room, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · exact owed h hm plain
  · rename_i owes
    split at h
    · rename_i run
      simp only [rowStep] at h
      split at h
      · cases h
      · rename_i f callers eq
        split at h
        · cases h
        · rename_i store evs ctl row
          obtain ⟨apart, received, names, free⟩ := given st f callers store evs ctl hs run owes eq row
          refine control h ?_ apart names ?_
          · show Free V _
            rw [Machine.noteClaims_store, Machine.emit_store]
            exact free
          · have count := FrameSample.afterRow_counts m st.id store evs f.origin
            unfold FrameSample.afterRow at count
            exact (receives_counts count ctl).trans received
    · split at h
      · cases h
      · split at h
        · rename_i reduced
          split at h
          · rename_i joins
            cases h
            have before := still (emit hm _ _) (.ofReduces reduced)
            have same := (OwnStep.reduceCells_strands _ reduced).trans (Machine.emit_strands _ _ _)
            have after := joined before (fun z hz => results z (same ▸ hz)) joins
            refine set ?_ _
            exact Free.drops (emit after _ _) _
          · cases h
        · cases h
    · rename_i k dest writes next produced eq
      cases produced with
      | none => cases h
      | some v =>
        have value : v.targets = none := host st mem k dest writes next v eq
        try dsimp only at h
        split at h
        · rename_i stored
          cases h
          exact set (wrote (emit hm _ _) stored value) _
        · cases h
    · simp only [atomicStep] at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h
           exact set (emit hm _ _) _)
        | (cases h
           exact set hm _)

/-- An outcome that the host supplies is a value. -/
theorem produced {s : StrandId}
    (given : ∀ (st : Strand P) k dest writes next, m.strand? s = some st → st.mode = .host k dest writes next none →
      env.inputs.hostValues st.origin k writes = true)
    (h : produceStep env m s = some n) (hm : Good V m) : Good V n := by
  unfold produceStep at h
  split at h
  · cases h
  · rename_i st hs
    split at h
    · rename_i k dest writes next eq
      obtain ⟨_, values⟩ := supplied (reached := st.reached) (given st _ _ _ _ hs eq)
      split at h
      · dsimp only at h
        split at h
        · rename_i made
          cases h
          obtain ⟨u, written, rfl⟩ := produce_writes made
          have wide : Good V u := pairs (emit hm _ _) written values
          exact wide
        · cases h
      · cases h
    · cases h

/-- **Where a step's references come from.** Each was there before the step, or
the step is a row's that recorded it, or passed it to an activation that the
step begins. -/
theorem fed {z : Machine P} {src : StepSource} (stays : RowsStayLocalIn c env z)
    (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n) (rest : Reaches c env n z)
    {R : Root} {h : Held} (found : n.store.root? R = some h) (ne : h.places ≠ []) :
    m.store.root? R = some h ∨ ∃ (s : StrandId) (st : Strand P) (f : Frame P) (callers : List (Frame P)) (s' : Store)
      (evs : List RowEvent) (ctl : Control P), src = .strand s ∧ m.strand? s = some st ∧ st.mode = .run ∧
      st.pending = [] ∧ st.frames = f :: callers ∧
      execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok s' evs ctl ∧
      ((∃ ts b, RowEvent.refBind R ts b ∈ evs ∧ h.places = ts ++ b.places) ∨
        h ∈ ctl.passes ∧ ∃ b i, R = .binding b i ∧ ¬ FrameStep.Allocated m b) := by
  have base : Good (fun R h => m.store.root? R ≠ some h) m := fun _ _ no found => absurd found no
  have refs := refs_reaches (stay_before stays (.step _ _ _ src step rest)) reach
  have close : Good (fun R h => m.store.root? R ≠ some h) n → m.store.root? R = some h := fun good =>
    Classical.byContradiction fun no => ne (good R h no found)
  cases src with
  | terminate =>
    simp only [stepAt, terminateStep] at step
    repeat' split at step
    all_goals first
      | (cases step; done)
      | (cases step; exact .inl found)
  | host s =>
    have step' := step
    simp only [stepAt] at step'
    split at step'
    · refine .inl (close (produced (fun st k dest writes next hs mode => ?_) step' base))
      have id : st.id = s := Lineage.foundId hs
      subst id
      exact stays.2.1 m n st k dest writes next reach step rest hs mode
    · cases step'
  | strand s =>
    obtain ⟨n', e, next⟩ := stepBy_next step
    have eq := ReplaySteps.commitOf step next
    by_cases row : ∃ st, m.strand? s = some st ∧ st.mode = .run ∧ st.pending = []
    · obtain ⟨st, look, mode, owes⟩ := row
      obtain ⟨hend, ⟨x, look', live⟩, room⟩ := stepStrand_next_shape next
      obtain rfl := Option.some.inj (look.symm.trans look')
      have mem : st ∈ m.strands := List.mem_of_find?_eq_some look
      have raw := next
      rw [stepStrand_row hend look live room owes mode] at raw
      unfold rowStep at raw
      split at raw
      · cases raw
      · rename_i f fs frames
        have frames' : st.frames = f :: fs := frames
        split at raw
        · cases raw
        · rename_i u evs ctl ran
          have w := struct_reaches reach
          have id : st.id = s := Lineage.foundId look
          subst id
          have ready : FrameReach.Ready m (ReplaySteps.rowMachine m st.id u evs) st f fs :=
            { inv := w.inv, nd := w.nd, mem, live, pending := owes, mode, frames := frames'
              org := w.org st mem f (by rw [frames']; exact List.mem_cons_self)
              strands := ReplaySteps.rowMachine_strands _ _ _ _
              counts := ReplaySteps.rowMachine_counts _ _ _ _
              acts := by
                rw [ReplaySteps.rowMachine_store]
                exact (FrameStep.execRow_frame _ _ _ _ _ _ ran w.inv.bound).2.1 }
          obtain ⟨_, _, _, _, _, _, from_⟩ := ready.control raw
          obtain ⟨value, valid, _⟩ := stays.1 m st f fs u evs ctl ⟨reach, n, step, rest⟩ mem mode owes frames' ran
          have found' : n'.store.root? R = some h := by
            rw [eq] at found
            exact found
          have how := from_ ((receives_counts (ReplaySteps.rowMachine_counts _ _ _ _ _) ctl).trans value) R h found' ne
          rw [ReplaySteps.rowMachine_store] at how
          rcases how with old | ⟨b, i, root, fresh, passed⟩
          · exact ((row_recorded valid ran).2 R h old ne).imp id fun bound =>
              ⟨st.id, st, f, fs, u, evs, ctl, rfl, look, mode, owes, frames', ran, .inl bound⟩
          · exact .inr ⟨st.id, st, f, fs, u, evs, ctl, rfl, look, mode, owes, frames', ran,
              .inr ⟨FrameReach.binds_passes passed, b, i, root, fresh⟩⟩
    · have good : Good (fun R h => m.store.root? R ≠ some h) n' :=
        own (fun st _ _ _ _ _ look mode owes _ _ => absurd ⟨st, look, mode, owes⟩ row) refs.plain refs.result refs.host
          next base
      exact .inl (close (by rw [eq]; exact good))

end StepValues

#print axioms StepValues.fed

end Kernel.CallProof.InputReach
