module

public import Whitefoot.CopyNames
public import Whitefoot.ConcurrencyProof.ReferencesOpen
public import Whitefoot.ConcurrencyProof.FirstFrames
public import Whitefoot.ConcurrencyProof.StepWalk
public import Whitefoot.ReadyArrivalsProof

/-!
# No strand's row names a member's copy, and no reference selects a temporary

Where every row of a code is plain (`RowPlain`) and the host supplies values
and no references, which `RowsStayLocalIn` says of an execution's steps
[HOST-3], no reference the machine holds in its store, as a context's result or
as a host call's outcome, and none it has recorded, ever selects a place of a
member's copy or of a temporary the construct table keeps (`Machine.Plain`).
So each row an execution runs is defined as its check against the copies' names
is (`copyNamesApart_of_plainRows`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel

variable {C P : Type}

/-- An outcome the host has produced for a waiting call selects no place of a
copy or of a temporary. -/
def Mode.PlainOutcome : Mode P → Prop
  | .host _ _ _ _ (some v) => v.Plain
  | _ => True

/-- A strand whose result, and whose host call's outcome, select none. -/
def Strand.Plain (st : Strand P) : Prop := (∀ h, st.result = some h → h.Plain) ∧ st.mode.PlainOutcome

/-- A machine that holds, and has recorded, no reference that selects a place
of a copy or of a temporary. -/
structure Machine.Plain (m : Machine P) : Prop where
  store : StorePlain m.store
  strands : ∀ st ∈ m.strands, st.Plain
  trace : KindsAll EvKind.Open m

namespace CopiesUnnamed

open FrameStep StepWalk ReadyArrivalsProof FrameReach

variable {m n : Machine P}

/-- Close that the events a step adds record no reference. -/
local macro "kinds_open" : tactic => `(tactic|
  (repeat (refine RefsOpen.more True.intro ?_)
   first
     | exact RefsOpen.none_
     | exact RefsOpen.ends
     | exact RefsOpen.maps fun _ => True.intro))

private theorem remade (h : m.Plain) (same : n.strands = m.strands) (store : StorePlain n.store)
    (trace : RefsOpen m n := by exact RefsOpen.same rfl) : n.Plain :=
  ⟨store, fun st hst => h.strands st (same ▸ hst), trace h.trace⟩

private theorem keep (h : m.Plain) (same : n.strands = m.strands) (store : n.store = m.store)
    (trace : RefsOpen m n := by exact RefsOpen.same rfl) : n.Plain :=
  remade h same (store ▸ h.store) trace

private theorem quiet {V : Held → Prop} (h : m.Plain) (same : n.strands = m.strands)
    (q : Quiet V m.store n.store) (ok : ∀ v, V v → v.Plain) (trace : RefsOpen m n) : n.Plain :=
  remade h same (h.store.quiet q ok) trace

private theorem wrote {y : StrandId} {hs : List ObjId} {p : Place} {v : Held} (h : m.Plain)
    (ok : lifecycleWrite m y hs p v = .ok n) (plain : v.Plain) : n.Plain :=
  quiet h (lifecycleWrite_strands ok) (.ofWrite ok) (by intro _ e; subst e; exact plain) (RefsOpen.ofWrite ok plain)

private theorem pairs {y : StrandId} {hs : List ObjId} {ws : List (Place × Held)} (h : m.Plain)
    (ok : writePairs m y hs ws = .ok n) (plain : ∀ v, (∃ p, (p, v) ∈ ws) → v.Plain) : n.Plain :=
  quiet h (writePairs_strands ok) (.ofPairs ok) plain (RefsOpen.ofPairs ok plain)

private theorem finish (h : m.Plain) (e : Option (List Held)) : ({ m with ended := e } : Machine P).Plain := keep h rfl rfl

private theorem still (h : m.Plain) (same : n.strands = m.strands) (q : Still m.store n.store)
    (trace : RefsOpen m n) : n.Plain :=
  remade h same (h.store.still q) trace

private theorem emit (h : m.Plain) (y : StrandId) (ks : List EvKind)
    (kinds : ∀ k ∈ ks, k.Open := by kinds_open) : (m.emit y ks).Plain :=
  keep h (Machine.emit_strands _ _ _) (Machine.emit_store _ _ _) (RefsOpen.emit kinds)

private theorem guardEvents {header : Atomic} {o : ObjId} {reads : List Access} :
    ∀ k ∈ header.effects o ++ reads.map EvKind.access, k.Open := by
  intro k hk
  rcases List.mem_append.mp hk with effect | read
  · obtain ⟨_, _, _, rfl⟩ := Atomic.effects_of effect
    exact True.intro
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp read
    exact True.intro

private theorem counted (h : m.Plain) (o : StrandId) (k : Counts) : (m.setCounts o k).Plain := keep h rfl rfl

private theorem noted (h : m.Plain) (o : StrandId) (site : Nat) (pt : P) : (m.noteLaunch o site pt).Plain :=
  keep h rfl rfl

private theorem set (h : m.Plain) {y : Strand P} (hy : y.Plain) : (m.setStrand y).Plain := by
  refine ⟨h.store, fun x hx => ?_, h.trace⟩
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
  split
  · exact hy
  · exact h.strands z hz

private theorem append (h : m.Plain) {y : Strand P} (same : n.strands = m.strands ++ [y])
    (store : StorePlain n.store) (hy : y.Plain) (trace : RefsOpen m n := by exact RefsOpen.same rfl) :
    n.Plain := by
  refine ⟨store, fun x hx => ?_, trace h.trace⟩
  rw [same] at hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h.strands x hx
  · obtain rfl := List.mem_singleton.mp hx
    exact hy

private theorem new {st : Strand P} (result : st.result = none) (mode : st.mode = .run) : st.Plain := by
  refine ⟨fun h e => ?_, ?_⟩
  · rw [result] at e
    cases e
  · rw [mode]
    exact True.intro

private theorem goto {st : Strand P} {next : P} (h : st.Plain) : (Strand.goto st next).Plain := by
  unfold Strand.goto
  split
  · exact h
  · exact h

private theorem initial_plain {cells : List Cell} :
    ∀ a ∈ ((List.range cells.length).zip cells).filterMap
        (fun (i, cl) => cl.initialCopy.map fun h => (copyName i, h)), a.2.Plain := by
  intro a ha
  obtain ⟨⟨i, cl⟩, _, e⟩ := List.mem_filterMap.mp ha
  obtain ⟨h, first, rfl⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨v, rfl⟩ := Cell.initial_owned first
  exact owned_plain _

private theorem launch (s o : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach) :
    ∀ (entries : List (P × List (String × Held))) (i : Nat) (m : Machine P), m.Plain →
      (∀ e ∈ entries, ∀ a ∈ e.2, a.2.Plain) → (startMembers m s o site cells r i entries).1.Plain
  | [], _, _, h, _ => h
  | (entry, args) :: rest, i, m, h, good => by
    rw [startMembers_cons]
    refine launch s o site cells r rest (i + 1) _ ?_ fun e he => good e (List.mem_cons_of_mem _ he)
    unfold startNext
    refine emit ?_ _ _ (RefsOpen.more True.intro (RefsOpen.binds (good _ List.mem_cons_self)))
    unfold startBase
    refine append h rfl (h.store.bind fun a ha => ?_) (new rfl rfl)
    rcases List.mem_append.mp ha with ha | ha
    · exact good _ List.mem_cons_self a ha
    · exact initial_plain a ha

private theorem inOrder (o : StrandId) (site : Nat) :
    ∀ (entries : List (P × List (String × Held))) (i : Nat) (m : Machine P), m.Plain →
      (∀ e ∈ entries, ∀ a ∈ e.2, a.2.Plain) → (inOrderMembers m o site i entries).1.Plain
  | [], _, _, h, _ => h
  | (entry, args) :: rest, i, m, h, good => by
    rw [inOrderMembers_cons]
    refine inOrder o site rest (i + 1) (inOrderNext m o site i args) ?_
      fun e he => good e (List.mem_cons_of_mem _ he)
    unfold inOrderNext
    exact remade h rfl (h.store.bind (good _ List.mem_cons_self))

/-- The events that bind the parameters of members executed in order. -/
private theorem binding {fs : List (Frame P)} {members : List (P × List (String × Held))}
    (good : ∀ e ∈ members, ∀ a ∈ e.2, a.2.Plain) :
    ∀ k ∈ (fs.zip members).flatMap fun (g, (_, args)) => bindEvents g.act args, k.Open :=
  RefsOpen.flat fun ⟨_, e, args⟩ hx => RefsOpen.binds (good (e, args) (List.of_mem_zip hx).2)

private theorem returned {ds : List Place} {results : List Owned} {b : Bool} :
    ∀ v, (∃ p, (p, v) ∈ if b = true then ds.zip (results.map Held.owned) else []) → v.Plain := by
  rintro v ⟨p, mem⟩
  split at mem
  · obtain ⟨w, _, rfl⟩ := List.mem_map.mp (List.of_mem_zip mem).2
    exact owned_plain w
  · cases mem

private theorem ended (h : m.Plain) (s : StrandId) (act : ActId) : (m.lastReturn s act).Plain := by
  refine remade h (Machine.lastReturn_strands _ _ _) ?_ ?_
  · rw [Machine.lastReturn_store]
    split
    · exact h.store
    · exact h.store.drops [act]
  · unfold Machine.lastReturn
    split
    · exact RefsOpen.same rfl
    · exact (RefsOpen.emit RefsOpen.ends).trans (RefsOpen.same rfl)

/-- A value that selects no target selects no place. -/
private theorem value_plain {h : Held} (none : h.targets.isNone = true) : h.Plain := by
  cases h with
  | owned v => exact owned_plain v
  | ref _ _ => cases none
  | range _ _ _ => cases none

private theorem supplied {env : Env} {o : StrandId} {k : Nat} {writes : List Place} {reached : Place → Place}
    (h : env.inputs.hostValues o k writes = true) : (env.inputs.hostOutcome o k).Plain ∧
      ∀ v, (∃ p, (p, v) ∈ (writes.map reached).zip (env.inputs.hostWrites o k)) → v.Plain := by
  unfold Inputs.hostValues at h
  obtain ⟨outcome, given⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨value_plain outcome, ?_⟩
  rintro v ⟨p, mem⟩
  rw [List.zip_map_left] at mem
  obtain ⟨⟨q, w⟩, hw, eq⟩ := List.mem_map.mp mem
  cases eq
  exact value_plain (List.all_eq_true.mp given _ hw)

private theorem control {env : Env} {st : Strand P} {f : Frame P} {callers : List (Frame P)} {ctl : Control P}
    {accs : List Access} {eff e : List Effect} (h : applyControl env m st f callers ctl accs eff = .next n e)
    (hm : m.Plain) (hst : st.Plain) (pass : ∀ v ∈ ctl.passes, v.Plain) (inputs : ctl.takesInput = false)
    (given : ∀ fn args dest writes next, ctl = .host fn args false dest writes next →
      env.inputs.hostValues f.origin (m.counts f.origin).hostCalls writes = true) :
    n.Plain := by
  obtain ⟨result, mode⟩ := hst
  cases ctl with
  | goto next =>
    simp only [applyControl] at h
    cases h
    exact set hm ⟨result, mode⟩
  | call entry args dests resume =>
    simp only [applyControl] at h
    cases h
    have bound : ∀ a ∈ args, a.2.Plain := fun a ha => pass _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
    refine set (counted (emit ?_ _ _ (RefsOpen.binds bound)) _ _) ⟨result, mode⟩
    exact remade hm rfl (hm.store.bind bound)
  | ret results =>
    cases callers <;> simp only [applyControl] at h
    all_goals repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h
         exact emit (finish hm _) _ _)
      | (cases h
         exact set (wrote hm (by assumption) (owned_plain _)) ⟨result, mode⟩)
      | (cases h
         refine set (pairs (m := Machine.dropActivation (m.emit st.id (activationEnd m f.act)) f.act) ?_
           (by assumption) (by
             rintro v ⟨p, mem⟩
             first
               | exact returned v ⟨p, mem⟩
               | (obtain ⟨w, _, rfl⟩ := List.mem_map.mp (List.of_mem_zip mem).2
                  exact owned_plain w)
               | cases mem)) ⟨result, mode⟩
         exact remade (emit hm _ _) rfl ((emit hm _ _).store.drops [f.act]))
      | (cases h
         refine set (ended hm _ _) ⟨fun v eq => ?_, mode⟩
         split at eq
         · obtain ⟨w, _, rfl⟩ := Option.map_eq_some_iff.mp eq
           exact owned_plain w
         · cases eq)
      | (cases h
         refine set (ended hm _ _) ⟨fun v eq => ?_, mode⟩
         obtain ⟨w, _, rfl⟩ := Option.map_eq_some_iff.mp eq
         exact owned_plain w)
      | (cases h
         exact set (ended hm _ _) ⟨fun v eq => (by cases eq), mode⟩)
  | tail entry args rel =>
    have bound : ∀ a ∈ args, a.2.Plain := fun a ha => pass _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
    simp only [applyControl] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h
         refine set (counted (emit ?_ _ _ (RefsOpen.binds bound)) _ _) ⟨result, mode⟩
         exact remade hm rfl (hm.store.bind bound))
  | start entry args dest next walk =>
    simp only [applyControl] at h
    cases h
    have bound : ∀ a ∈ args, a.2.Plain := fun a ha => pass _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
    refine set (emit (counted ?_ _ _) _ _ (RefsOpen.more (by exact True.intro) (RefsOpen.binds bound))) ⟨result, mode⟩
    exact append hm rfl (hm.store.bind bound) (new rfl rfl)
  | join next =>
    simp only [applyControl] at h
    cases h
    exact set hm ⟨result, True.intro⟩
  | joinOne dest next =>
    simp only [applyControl] at h
    split at h
    · cases h
      exact set hm ⟨result, True.intro⟩
    · cases h
  | overlap members cells next =>
    have good : ∀ e ∈ members, ∀ a ∈ e.2, a.2.Plain := fun e he a ha =>
      pass _ (List.mem_flatMap.mpr ⟨e, he, List.mem_map.mpr ⟨a, ha, rfl⟩⟩)
    simp only [applyControl] at h
    split at h
    · cases h
      exact set (noted (launch _ _ _ _ _ members 0 _ (counted hm _ _) good) _ _ _) ⟨result, True.intro⟩
    · cases h
      exact set (noted (emit (inOrder _ _ members 0 _ (counted hm _ _) good) _ _ (binding good)) _ _ _) ⟨result, mode⟩
  | create kind walk v dest next =>
    simp only [applyControl] at h
    split at h
    · cases h
      exact set (counted (still hm (create_strands (by assumption)) (.ofCreate (by assumption))
        (RefsOpen.ofCreate (by assumption))) _ _)
        ⟨result, mode⟩
    · cases h
  | share o dest next =>
    simp only [applyControl] at h
    split at h
    · cases h
      exact set (still hm (OwnStep.share_strands (by assumption)) (.ofShare (by assumption))
        (RefsOpen.ofShare (by assumption))) ⟨result, mode⟩
    · cases h
  | close handle dest next =>
    simp only [applyControl] at h
    split at h
    · cases h
      exact set (still hm (OwnStep.close_strands (by assumption)) (.ofClose (by assumption))
        (RefsOpen.ofClose (by assumption))) ⟨result, mode⟩
    · cases h
  | scopeExit ends rel next =>
    simp only [applyControl] at h
    split at h
    · cases h
      refine set ?_ ⟨result, mode⟩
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
         exact set (still hm (OwnStep.begins_strands (by assumption)) (.ofBegins (by assumption))
           (RefsOpen.ofBegins (by assumption)))
           ⟨result, True.intro⟩)
  | atomicEnd next =>
    simp only [applyControl] at h
    split at h
    · cases h
      exact set (still hm (OwnStep.complete_strands _ (by assumption)) (.ofComplete (by assumption))
        (RefsOpen.ofComplete (by assumption)))
        ⟨result, mode⟩
    · cases h
  | host fn args waits dest writes next =>
    simp only [applyControl] at h
    split at h
    · split at h
      · cases h
      · cases h
        refine set ?_ ⟨result, True.intro⟩
        exact emit (counted hm _ _) _ _
    · rename_i now
      have now : waits = false := by simpa using now
      subst now
      obtain ⟨outcome, values⟩ := supplied (reached := st.reached) (given _ _ _ _ _ rfl)
      split at h
      · cases h
      · rename_i written
        split at h
        · rename_i stored
          cases h
          exact set (wrote (pairs (emit (counted hm _ _) _ _) written values) stored outcome) ⟨result, mode⟩
        · cases h
  | input => cases inputs
  | endExecution fn args status dest =>
    simp only [applyControl] at h
    split at h
    · cases h
    · cases h
      exact counted (emit (finish hm _) _ _) _ _

private theorem owed {st : Strand P} {p : Pending} {e : List Effect} (h : pendingStep m st p = .next n e)
    (hm : m.Plain) (hst : st.Plain) : n.Plain := by
  obtain ⟨result, mode⟩ := hst
  cases p with
  | release q walk =>
    simp only [pendingStep] at h
    split at h
    · cases h
      exact set (still hm (release_strands (by assumption)) (.ofRelease (by assumption))
        (RefsOpen.ofRelease (by assumption))) ⟨result, mode⟩
    · cases h
  | endOfLife o r =>
    simp only [pendingStep] at h
    split at h
    · cases h
      refine set (quiet hm (endOfLife_strands (by assumption)) (.ofLife (by assumption)) ?_
        (RefsOpen.ofLife (by assumption))) ⟨result, mode⟩
      rintro v ⟨k, root⟩
      exact hm.store _ _ root
    · cases h
  | drop act =>
    simp only [pendingStep] at h
    split at h
    · cases h
    · cases h
      refine set ?_ ⟨result, mode⟩
      exact remade (emit hm _ _) rfl ((emit hm _ _).store.drops [act])

private theorem joined {r : StrandReach} {y : StrandId} {ids : List StrandId} (hm : m.Plain)
    (h : joinResults m y r ids = .ok n) : n.Plain := by
  refine quiet hm (OwnStep.joinResults_strands _ h) (.ofResults h) ?_
    (RefsOpen.ofResults h fun st hst => (hm.strands st hst).1)
  rintro v ⟨i, _, x, hx, eq⟩
  exact (hm.strands x (List.mem_of_find?_eq_some hx)).1 v eq

variable [Code C P] {c : C} {env : Env}

private theorem own (rows : ∀ pt act, RowPlain (Code.rowAt c pt act)) {s : StrandId} {e : List Effect}
    (given : ∀ (st : Strand P) (f : Frame P) (callers : List (Frame P)) (s' : Store) (evs : List RowEvent)
      (ctl : Control P), st ∈ m.strands → st.id = s → st.mode = .run → st.pending = [] → st.frames = f :: callers →
      execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok s' evs ctl →
      ctl.receivesValue env m f.origin = true)
    (h : stepStrand c env m s = .next n e) (hm : m.Plain) : n.Plain := by
  obtain ⟨live, ⟨st, hs, active⟩, room⟩ := stepStrand_next_shape h
  have hst : st.Plain := hm.strands st (List.mem_of_find?_eq_some hs)
  simp only [stepStrand, live, hs, active, room, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · exact owed h hm hst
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
          have received := given st f callers store evs ctl (List.mem_of_find?_eq_some hs)
            (by simpa using List.find?_some hs) run owes eq row
          obtain ⟨_, plain, records, _, inputs, passes⟩ :=
            (rows f.point f.act).checked _ _ _ _ _ hm.store (fun _ none_ => by cases none_) row
          obtain ⟨stamp, windows, h⟩ := Machine.stamped h
          refine control h ?_ hst passes inputs ?_
          rotate_left
          · rintro fn args dest writes next rfl
            rw [ReplaySteps.stamped_counts]
            exact received
          rw [Machine.afterStampedRow_eq]
          refine remade hm ?_ ?_ fun old =>
            KindsAll.claims (KindsAll.emit (m := { m with store }) (fun k hk => ?_) (KindsAll.of_trace rfl old)) _
          · rw [Machine.noteClaims_strands, Machine.emit_strands]
          · rw [Machine.noteClaims_store, Machine.emit_store]
            exact plain
          · rcases List.mem_append.mp hk with hk | hk
            · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
              cases e with
              | access => trivial
              | refBind => exact records _ he
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hk
              trivial
    · split at h
      · cases h
      · split at h
        · rename_i reduced
          split at h
          · rename_i results
            cases h
            have before : Machine.Plain _ :=
              still (emit hm _ _) (OwnStep.reduceCells_strands _ reduced) (.ofReduces reduced)
                (RefsOpen.ofReduces reduced)
            have after := fun y ks kinds => emit (joined before results) y ks kinds
            refine set ?_ (goto ⟨hst.1, True.intro⟩)
            refine remade (after _ _ ?_) rfl ((after _ _ ?_).store.drops _) <;>
              exact RefsOpen.flat fun _ _ => RefsOpen.ends
          · cases h
        · cases h
    · rename_i k dest writes next produced eq
      cases produced with
      | none => cases h
      | some v =>
        have plain : v.Plain := by
          have mode := hst.2
          have eq : st.mode = .host k dest writes next (some v) := eq
          rw [eq] at mode
          exact mode
        try dsimp only at h
        split at h
        · rename_i stored
          cases h
          exact set (wrote (emit hm _ _) stored plain) (goto ⟨hst.1, True.intro⟩)
        · cases h
    · simp only [atomicStep] at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h
           exact set (emit hm _ _) ⟨hst.1, True.intro⟩)
        | (cases h
           exact set (emit hm _ _ guardEvents) (goto ⟨hst.1, True.intro⟩))
        | (cases h
           exact set hm ⟨hst.1, True.intro⟩)

private theorem produced {s : StrandId}
    (given : ∀ (st : Strand P) k dest writes next, m.strand? s = some st → st.mode = .host k dest writes next none →
      env.inputs.hostValues st.origin k writes = true)
    (h : produceStep env m s = some n) (hm : m.Plain) : n.Plain := by
  unfold produceStep at h
  split at h
  · cases h
  · rename_i st hs
    have result := (hm.strands st (List.mem_of_find?_eq_some hs)).1
    split at h
    · rename_i k dest writes next eq
      obtain ⟨outcome, values⟩ := supplied (reached := st.reached) (given st _ _ _ _ hs eq)
      split at h
      · dsimp only at h
        split at h
        · rename_i made
          cases h
          obtain ⟨u, written, rfl⟩ := produce_writes made
          have wide : u.Plain := pairs (emit hm _ _) written values
          have marked : (u.markHost m.trace.size).Plain :=
            keep (n := u.markHost m.trace.size) wide rfl rfl fun old => KindsAll.mark old _
          refine keep (m := (u.markHost m.trace.size).setStrand
            { st with mode := .host k dest writes next (some (env.inputs.hostOutcome st.origin k)) })
            (set marked ?_) rfl rfl
          exact ⟨result, outcome⟩
        · cases h
      · cases h
    · cases h

/-- An execution starts from such a machine. -/
theorem start (caller : (Code.entryStart (P := P) c).CallerPlain) : (Machine.start c : Machine P).Plain := by
  refine ⟨fun r h found => ?_, fun st hst => ?_, fun e he => ?_⟩
  · unfold Store.root? at found
    obtain ⟨⟨r', h'⟩, e, rfl⟩ := Option.map_eq_some_iff.mp found
    intro p hp
    obtain ⟨_, _, _, admits⟩ := Machine.start_selects (List.mem_of_find?_eq_some e) hp
    exact caller.admits admits
  · obtain rfl := List.mem_singleton.mp hst
    exact new rfl rfl
  · obtain ⟨_, _, _, ⟨_, _, _, k | k⟩ | ⟨x, v, ts, arg, targets, k⟩⟩ := Machine.start_event he
    · rw [k]
      exact True.intro
    · rw [k]
      exact True.intro
    · rw [k]
      intro p mem
      refine caller.admits ((Code.entryStart_formed c).refs _ arg p ?_)
      rcases mem with mem | mem
      · exact .inl (by show p ∈ v.targets.getD []; rw [targets]; exact mem)
      · exact .inr mem

/-- Immediate and waiting deliveries suffice for the copy-name proof.
A waiting outcome is checked at production, even without a resume. -/
structure Deliveries (c : C) (env : Env) (z : Machine P) : Prop where
  immediate : ∀ (u : Machine P) (st : Strand P) (f : Frame P) callers store evs ctl,
    StepTaken c env z u st.id → st ∈ u.strands → st.mode = .run → st.pending = [] →
    st.frames = f :: callers →
    execRow st.reach (Code.rowAt c f.point f.act) u.store [] = .ok store evs ctl →
    ctl.receivesValue env u f.origin = true
  waiting : ∀ (u v : Machine P) (st : Strand P) k dest writes next,
    Reaches c env (Machine.start c) u → stepAt c env u (.host st.id) = some v →
    Reaches c env v z → u.strand? st.id = some st → st.mode = .host k dest writes next none →
    env.inputs.hostValues st.origin k writes = true

theorem deliveries_of_local {z : Machine P} (stays : RowsStayLocalIn c env z) :
    Deliveries c env z :=
  ⟨fun u st f fs store es ctl taken mem mode pending frames row =>
    (stays.1 u st f fs store es ctl taken mem mode pending frames row).1, stays.2.1⟩

theorem plain_of_deliveries {z : Machine P} (caller : (Code.entryStart (P := P) c).CallerPlain)
    (rows : ∀ pt act, RowPlain (Code.rowAt c pt act)) (givenValues : Deliveries c env z)
    (passed : PassesThrough c env z m) : m.Plain := by
  refine reaches_invariant (c := c) (env := env) (m₀ := Machine.start c)
    (fun m : Machine P => Reaches c env m z → m.Plain) (fun _ => start caller) ?_ passed.1 passed.2
  intro m n src here hm step rest
  have hm := hm (.step _ _ _ src step rest)
  cases src with
  | terminate =>
    simp only [stepAt, terminateStep] at step
    repeat' split at step
    all_goals first
      | (cases step; done)
      | (cases step; exact keep hm rfl rfl (RefsOpen.same rfl))
      | (cases step; exact keep hm rfl rfl (RefsOpen.pushed rfl (by exact True.intro)))
  | host s =>
    simp only [stepAt] at step
    split at step
    · rename_i may
      refine produced (fun st k dest writes next hs mode => ?_) step hm
      have id : st.id = s := by simpa using List.find?_some hs
      subst id
      refine givenValues.waiting m n st k dest writes next here ?_ rest hs mode
      simp only [stepAt, may, ↓reduceIte]
      exact step
    · cases step
  | strand s =>
    have step : stepBy c env m s = some n := step
    have given : ∀ (st : Strand P) (f : Frame P) (callers : List (Frame P)) (s' : Store) (evs : List RowEvent)
        (ctl : Control P), st ∈ m.strands → st.id = s → st.mode = .run → st.pending = [] →
        st.frames = f :: callers → execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok s' evs ctl →
        ctl.receivesValue env m f.origin = true := by
      rintro st f callers s' evs ctl hst rfl mode owes frames row
      exact givenValues.immediate m st f callers s' evs ctl ⟨here, n, step, rest⟩ hst mode owes frames row
    obtain ⟨n', e, next⟩ := stepBy_next step
    simp only [stepBy, next] at step
    split at step
    · cases step
      exact keep (own rows given next hm) rfl rfl
    · cases step

/-- Every machine an execution whose steps stay local passes through is
plain. -/
theorem plain {z : Machine P} (caller : (Code.entryStart (P := P) c).CallerPlain)
    (rows : ∀ pt act, RowPlain (Code.rowAt c pt act)) (stays : RowsStayLocalIn c env z)
    (passed : PassesThrough c env z m) : m.Plain := by
  exact plain_of_deliveries caller rows (deliveries_of_local stays) passed

end CopiesUnnamed

theorem copyNamesApart_of_deliveries [Code C P] {c : C} {env : Env} {z m : Machine P}
    (caller : (Code.entryStart (P := P) c).CallerPlain)
    (rows : ∀ pt act, RowPlain (Code.rowAt c pt act)) (givenValues : CopiesUnnamed.Deliveries c env z)
    (passed : PassesThrough c env z m) (y : StrandId) : CopyNamesApart c m y := by
  intro st f fs store evs ctl _ _ _ _ run
  exact ((rows f.point f.act).checked _ _ _ _ _ (CopiesUnnamed.plain_of_deliveries caller rows givenValues passed).store
    (fun _ none_ => by cases none_) run).1

/-- Where every row of a code is plain, and so is each name the entry's caller
gives a binding, and the steps of an execution stay local, no row a strand
runs on its way names a member's copy. -/
theorem copyNamesApart_of_plainRows [Code C P] {c : C} {env : Env} {z m : Machine P}
    (caller : (Code.entryStart (P := P) c).CallerPlain)
    (rows : ∀ pt act, RowPlain (Code.rowAt c pt act)) (stays : RowsStayLocalIn c env z)
    (passed : PassesThrough c env z m) (y : StrandId) : CopyNamesApart c m y := by
  exact copyNamesApart_of_deliveries caller rows (CopiesUnnamed.deliveries_of_local stays) passed y

end Kernel
