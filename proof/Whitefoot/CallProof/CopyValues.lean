module

public import Whitefoot.CallProof.InputReach
public import Whitefoot.ConcurrencyProof.CopiesUnnamed
public import Whitefoot.ConcurrencyProof.MemberOrdinaryPlaces

/-! # No member's copy of a cell holds a reference

A member accumulates into its copy by operations on values [PAR-4]. The machine
starts each copy with a value. Of all its operations only a row, or the
arguments that a row passes, can store a reference. An argument has no copy's
name (`CopyNamesApart`), so what remains is one step of one row: a row records
no reference at a copy (`RowsSpareCopies`). `holdNone` proves from it that no
copy holds a reference at any turn of the execution.

Nothing here formalizes a sentence of the specification: it is proof machinery
for the operands of installed members.
-/

@[expose] public section


namespace Kernel.CallProof.InputReach

/-- **One step.** No row that a step before `m` ran bound a reference at a
member's copy of a cell. The row names no copy itself, so this asks that the
place a source row stores a reference at is none of the cells that its strand
accumulates: a cell's variable holds a value [PAR-4], and a reference is stored
in a variable of a reference's type [REF-1]. -/
def RowsSpareCopies {C P : Type} [Code C P] (c : C) (env : Env) (m : Machine P) : Prop :=
  ∀ (m₀ : Machine P) (st : Strand P) (f : Frame P) (callers : List (Frame P)) (s' : Store) (evs : List RowEvent)
      (ctl : Control P),
    StepTaken c env m m₀ st.id → st ∈ m₀.strands → st.mode = .run → st.pending = [] → st.frames = f :: callers →
    execRow st.reach (Code.rowAt c f.point f.act) m₀.store [] = .ok s' evs ctl →
    ∀ R ts b, RowEvent.refBind R ts b ∈ evs → ¬ MemberCopy R

namespace CopyValues

open FrameStep StepWalk ReadyArrivalsProof FrameReach

variable {P : Type} {m n : Machine P} {s t : Store}

/-- No copy holds a reference in a store. -/
def Free (s : Store) : Prop := ∀ R h, MemberCopy R → s.root? R = some h → h.places = []

abbrev Good (m : Machine P) : Prop := Free m.store

theorem Free.quiet {V : Held → Prop} (h : Free s) (q : Quiet V s t) (ok : ∀ v, V v → v.places = []) : Free t := by
  intro R v copy found
  refine Classical.byContradiction fun ne => ?_
  rcases q.refs R v found ne with old | new
  · exact ne (h R v copy old)
  · exact ne (ok v new)

theorem Free.drops (h : Free s) (acts : List ActId) : Free (acts.foldl Store.dropActivation s) :=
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

theorem copy_reserved (i : Nat) : (copyName i).startsWith copyPrefix = true := by
  rw [copyName, String.startsWith_string_iff, String.toList_append]
  exact ⟨_, rfl⟩

/-- Arguments that store no reference under a copy's name. -/
def Args (args : List (String × Held)) : Prop := ∀ a ∈ args, PlainName a.1 ∨ a.2.places = []

theorem Free.bind (h : Free s) {act : ActId} {args : List (String × Held)} (ok : Args args) :
    Free (bindArgs s act args) := by
  intro R v copy found
  rcases bind_named found with old | ⟨a, mem, root, rfl⟩
  · exact h R v copy old
  · rcases ok a mem with plain | none_
    · obtain ⟨b, i, _, eq⟩ := copy
      have name := (Root.binding.inj (root.symm.trans eq)).2
      have reserved := copy_reserved i
      rw [← name, plain] at reserved
      cases reserved
    · exact none_

theorem args_of {args : List (String × Held)}
    (h : (args.all fun a => !a.1.startsWith copyPrefix) = true) : Args args := by
  intro a mem
  have plain : (!a.1.startsWith copyPrefix) = true := List.all_eq_true.mp h a mem
  refine .inl ?_
  cases reserved : a.1.startsWith copyPrefix with
  | false => exact reserved
  | true =>
    rw [reserved] at plain
    cases plain

private theorem wrote {y : StrandId} {hs : List ObjId} {p : Place} {v : Held} (h : Good m)
    (ok : lifecycleWrite m y hs p v = .ok n) (value : v.targets = none) : Good n :=
  Free.quiet h (.ofWrite ok) (by intro _ e; subst e; exact value_places value)

private theorem pairs {y : StrandId} {hs : List ObjId} {ws : List (Place × Held)} (h : Good m)
    (ok : writePairs m y hs ws = .ok n) (values : ∀ v, (∃ p, (p, v) ∈ ws) → v.targets = none) : Good n :=
  Free.quiet h (.ofPairs ok) fun v mem => value_places (values v mem)

private theorem still (h : Good m) (q : Still m.store n.store) : Good n := Free.quiet h q fun _ no => no.elim

private theorem finish (h : Good m) (e : Option (List Held)) : Good ({ m with ended := e } : Machine P) := h

private theorem emit (h : Good m) (y : StrandId) (ks : List EvKind) : Good (m.emit y ks) := by
  show Free (m.emit y ks).store
  rw [Machine.emit_store]
  exact h

private theorem counted (h : Good m) (o : StrandId) (k : Counts) : Good (m.setCounts o k) := h

private theorem noted (h : Good m) (o : StrandId) (site : Nat) (pt : P) : Good (m.noteLaunch o site pt) := h

private theorem set (h : Good m) (y : Strand P) : Good (m.setStrand y) := h

private theorem initial {cells : List Cell} :
    Args (((List.range cells.length).zip cells).filterMap
      (fun (i, cl) => cl.initialCopy.map fun h => (copyName i, h))) := by
  intro a ha
  obtain ⟨⟨i, cl⟩, _, e⟩ := List.mem_filterMap.mp ha
  obtain ⟨h, first, rfl⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨v, rfl⟩ := Cell.initial_owned first
  exact .inr (owned_places v)

private theorem launch (s o : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach) :
    ∀ (entries : List (P × List (String × Held))) (i : Nat) (m : Machine P), Good m →
      (∀ e ∈ entries, Args e.2) → Good (startMembers m s o site cells r i entries).1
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
    ∀ (entries : List (P × List (String × Held))) (i : Nat) (m : Machine P), Good m →
      (∀ e ∈ entries, Args e.2) → Good (inOrderMembers m o site i entries).1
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

private theorem ended (h : Good m) (s : StrandId) (act : ActId) : Good (m.lastReturn s act) := by
  show Free (m.lastReturn s act).store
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
    (hm : Good m) (names : ctl.outsideCopies = true) (given : ctl.receivesValue env m f.origin = true) : Good n := by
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
    exact Free.bind hm (args_of names)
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
         exact Free.bind hm (args_of names))
  | start entry args dest next walk =>
    simp only [applyControl] at h
    cases h
    refine set (emit (counted ?_ _ _) _ _) _
    exact Free.bind hm (args_of names)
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
    have good : ∀ e ∈ members, Args e.2 := fun e he => args_of (List.all_eq_true.mp names e he)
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
    (hm : Good m) (plain : ∀ r h, m.store.root? r = some h → h.places ≠ [] → ∃ a i, r = .binding a i) : Good n := by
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

private theorem joined {r : StrandReach} {y : StrandId} {ids : List StrandId} (hm : Good m)
    (results : ∀ z ∈ m.strands, ∀ v, z.result = some v → v.targets = none)
    (h : joinResults m y r ids = .ok n) : Good n := by
  refine Free.quiet hm (.ofResults h) ?_
  rintro v ⟨i, _, x, hx, eq⟩
  exact value_places (results x (List.mem_of_find?_eq_some hx) v eq)

/-- A row stores a reference only where it records one. -/
theorem row_recorded {r : StrandReach} {row : Row P} {s t s₀ : Store} {acc evs : List RowEvent}
    {ctl : Control P} {a : ActId} (valid : evs.all (RowEvent.validOrigin s₀ a) = true)
    (run : execRow r row s acc = .ok t evs ctl) :
    (∀ e ∈ acc, e ∈ evs) ∧ ∀ q h, t.root? q = some h → h.places ≠ [] →
      s.root? q = some h ∨ ∃ ts b, RowEvent.refBind q ts b ∈ evs := by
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
            exact .inr ⟨ts, v.support, bind⟩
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

private theorem own {s : StrandId} {e : List Effect}
    (given : ∀ (st : Strand P) (f : Frame P) (callers : List (Frame P)) (s' : Store) (evs : List RowEvent)
      (ctl : Control P), m.strand? s = some st → st.mode = .run → st.pending = [] → st.frames = f :: callers →
      execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok s' evs ctl →
      ctl.receivesValue env m f.origin = true ∧ ctl.outsideCopies = true ∧ Free s')
    (plain : ∀ r h, m.store.root? r = some h → h.places ≠ [] → ∃ a i, r = .binding a i)
    (results : ∀ z ∈ m.strands, ∀ v, z.result = some v → v.targets = none)
    (host : ∀ z ∈ m.strands, HostValue z)
    (h : stepStrand c env m s = .next n e) (hm : Good m) : Good n := by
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
          obtain ⟨received, names, free⟩ := given st f callers store evs ctl hs run owes eq row
          refine control h ?_ names ?_
          · show Free _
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

private theorem produced {s : StrandId}
    (given : ∀ (st : Strand P) k dest writes next, m.strand? s = some st → st.mode = .host k dest writes next none →
      env.inputs.hostValues st.origin k writes = true)
    (h : produceStep env m s = some n) (hm : Good m) : Good n := by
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
          have wide : Good u := pairs (emit hm _ _) written values
          exact wide
        · cases h
      · cases h
    · cases h

/-- The start stores references only in its own activation, which is no
member's. -/
theorem start : Good (Machine.start c : Machine P) := by
  intro R h copy found
  refine Classical.byContradiction fun ne => ?_
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨x, eq, _⟩ := Machine.start_selects (EntryStart.mem_of_lookup found) hp
  obtain ⟨a, i, member, eq'⟩ := copy
  exact member ((congrArg Prod.fst (Root.binding.inj (eq'.symm.trans eq)).1).trans (EntryStart.act_fst _))

/-- At every machine an execution passes through no copy holds a reference. -/
theorem free {z : Machine P} (names : CopiesUnnamedIn c env z) (stays : RowsStayLocalIn c env z)
    (rows : RowsSpareCopies c env z) (passed : PassesThrough c env z m) : Good m := by
  refine reaches_invariant (c := c) (env := env) (m₀ := Machine.start c)
    (fun m : Machine P => Reaches c env m z → Good m) (fun _ => start) ?_ passed.1 passed.2
  intro m n src here hm step rest
  have path : Reaches c env m z := .step _ _ _ src step rest
  have hm := hm path
  cases src with
  | terminate =>
    simp only [stepAt, terminateStep] at step
    repeat' split at step
    all_goals first
      | (cases step; done)
      | (cases step; exact hm)
  | host s =>
    simp only [stepAt] at step
    split at step
    · rename_i may
      refine produced (fun st k dest writes next hs mode => ?_) step hm
      have id : st.id = s := by simpa using List.find?_some hs
      subst id
      refine stays.2.1 m n st k dest writes next here ?_ rest hs mode
      simp only [stepAt, may, ↓reduceIte]
      exact step
    · cases step
  | strand s =>
    have step : stepBy c env m s = some n := step
    have refs := refs_reaches (stay_before stays path) here
    have given : ∀ (st : Strand P) (f : Frame P) (callers : List (Frame P)) (s' : Store) (evs : List RowEvent)
        (ctl : Control P), m.strand? s = some st → st.mode = .run → st.pending = [] →
        st.frames = f :: callers → execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok s' evs ctl →
        ctl.receivesValue env m f.origin = true ∧ ctl.outsideCopies = true ∧ Free s' := by
      intro st f callers s' evs ctl look mode owes frames row
      have id : st.id = s := Lineage.foundId look
      subst id
      have mem : st ∈ m.strands := List.mem_of_find?_eq_some look
      have taken : StepTaken c env z m st.id := ⟨here, n, step, rest⟩
      obtain ⟨received, valid, _⟩ := stays.1 m st f callers s' evs ctl taken mem mode owes frames row
      refine ⟨received, Ordinary.checkedControl
        (names m st.id taken st f callers s' evs ctl look mode owes frames row), fun R h copy found => ?_⟩
      refine Classical.byContradiction fun ne => ?_
      rcases (row_recorded valid row).2 R h found ne with old | ⟨ts, b, bound⟩
      · exact ne (hm R h copy old)
      · exact rows m st f callers s' evs ctl taken mem mode owes frames row R ts b bound copy
    obtain ⟨n', e, next⟩ := stepBy_next step
    simp only [stepBy, next] at step
    split at step
    · cases step
      have good : Good n' := own given refs.plain refs.result refs.host next hm
      exact good
    · cases step

end CopyValues

/-- **No copy holds a reference.** One step of one row is left to the source. -/
theorem holdNone {C P : Type} [Code C P] {c : C} {env : Env} {ms : Nat → Machine P} {p : Nat} (run : RunTo c env ms p)
    (names : CopiesUnnamedIn c env (ms p)) (stays : RowsStayLocalIn c env (ms p))
    (rows : RowsSpareCopies c env (ms p)) : CopiesHoldNone ms p :=
  fun _ R h lt copy found => CopyValues.free names stays rows
    ⟨run.started (Nat.le_of_lt lt), run.reaches (Nat.le_of_lt lt) (Nat.le_refl p)⟩ R h copy found

#print axioms holdNone

end Kernel.CallProof.InputReach
