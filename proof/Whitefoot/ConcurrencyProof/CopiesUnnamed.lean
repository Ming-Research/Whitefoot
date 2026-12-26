import Whitefoot.CopyNames
import Whitefoot.ConcurrencyProof.StepWalk
import Whitefoot.ReadyArrivalsProof

/-!
# No strand's row names a member's copy

Where every row of a code is plain (`RowPlain`), no reference the machine
holds in its store or as a context's result ever selects a member's copy, and
no strand is at a host call, whose outcome is the environment's
(`Machine.Plain`). So each row an execution runs is defined as its check
against the copies' names is (`copyNamesApart_of_plainRows`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

namespace Kernel

variable {C P : Type}

def Mode.NoHost : Mode P → Prop
  | .host _ _ _ _ _ => False
  | _ => True

/-- A strand whose result selects no copy, and which is at no host call. -/
def Strand.Plain (st : Strand P) : Prop := (∀ h, st.result = some h → h.Plain) ∧ st.mode.NoHost

structure Machine.Plain (m : Machine P) : Prop where
  store : StorePlain m.store
  strands : ∀ st ∈ m.strands, st.Plain

namespace CopiesUnnamed

open FrameStep StepWalk ReadyArrivalsProof FrameReach

variable {m n : Machine P}

private theorem remade (h : m.Plain) (same : n.strands = m.strands) (store : StorePlain n.store) : n.Plain :=
  ⟨store, fun st hst => h.strands st (same ▸ hst)⟩

private theorem keep (h : m.Plain) (same : n.strands = m.strands) (store : n.store = m.store) : n.Plain :=
  remade h same (store ▸ h.store)

private theorem quiet {V : Held → Prop} (h : m.Plain) (same : n.strands = m.strands)
    (q : Quiet V m.store n.store) (ok : ∀ v, V v → v.Plain) : n.Plain :=
  remade h same (h.store.quiet q ok)

private theorem finish (h : m.Plain) (e : Option Held) : ({ m with ended := e } : Machine P).Plain := keep h rfl rfl

private theorem still (h : m.Plain) (same : n.strands = m.strands) (q : Still m.store n.store) : n.Plain :=
  remade h same (h.store.still q)

private theorem emit (h : m.Plain) (y : StrandId) (ks : List EvKind) : (m.emit y ks).Plain :=
  keep h (Machine.emit_strands _ _ _) (Machine.emit_store _ _ _)

private theorem counted (h : m.Plain) (o : StrandId) (k : Counts) : (m.setCounts o k).Plain := keep h rfl rfl

private theorem noted (h : m.Plain) (o : StrandId) (site : Nat) (pt : P) : (m.noteLaunch o site pt).Plain :=
  keep h rfl rfl

private theorem set (h : m.Plain) {y : Strand P} (hy : y.Plain) : (m.setStrand y).Plain := by
  refine ⟨h.store, fun x hx => ?_⟩
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
  split
  · exact hy
  · exact h.strands z hz

private theorem append (h : m.Plain) {y : Strand P} (same : n.strands = m.strands ++ [y])
    (store : StorePlain n.store) (hy : y.Plain) : n.Plain := by
  refine ⟨store, fun x hx => ?_⟩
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

private theorem passed {ctl : Control P} (h : ctl.outsideCopies = true) : ∀ x ∈ ctl.passes, x.Plain := by
  simp only [Control.outsideCopies, Bool.and_eq_true] at h
  intro x hx p hp
  exact List.all_eq_true.mp h.1 p (List.mem_append_right _ (List.mem_flatMap.mpr ⟨x, hx, hp⟩))

private theorem initial_plain {cells : List Cell} :
    ∀ a ∈ ((List.range cells.length).zip cells).filterMap
        (fun (i, cl) => cl.family.initialCopy.map fun h => (copyName i, h)), a.2.Plain := by
  intro a ha
  obtain ⟨⟨i, cl⟩, _, e⟩ := List.mem_filterMap.mp ha
  obtain ⟨h, first, rfl⟩ := Option.map_eq_some_iff.mp e
  cases family : cl.family with
  | op identity combine =>
    rw [family] at first
    cases first
    exact owned_plain _
  | mark constant =>
    rw [family] at first
    cases first

private theorem launch (s o : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach) :
    ∀ (entries : List (P × List (String × Held))) (i : Nat) (m : Machine P), m.Plain →
      (∀ e ∈ entries, ∀ a ∈ e.2, a.2.Plain) → (startMembers m s o site cells r i entries).1.Plain
  | [], _, _, h, _ => h
  | (entry, args) :: rest, i, m, h, good => by
    rw [startMembers_cons]
    refine launch s o site cells r rest (i + 1) _ ?_ fun e he => good e (List.mem_cons_of_mem _ he)
    unfold startNext
    refine emit ?_ _ _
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

private theorem returned {ds : List Place} {results : List Owned} {b : Bool} :
    ∀ v, (∃ p, (p, v) ∈ if b = true then ds.zip (results.map Held.owned) else []) → v.Plain := by
  rintro v ⟨p, mem⟩
  split at mem
  · obtain ⟨w, _, rfl⟩ := List.mem_map.mp (List.of_mem_zip mem).2
    exact owned_plain w
  · cases mem

private theorem ended (h : m.Plain) (s : StrandId) (act : ActId) : (m.lastReturn s act).Plain := by
  refine remade h (Machine.lastReturn_strands _ _ _) ?_
  rw [Machine.lastReturn_store]
  split
  · exact h.store
  · exact h.store.drops [act]

private theorem control {env : Env} {st : Strand P} {f : Frame P} {callers : List (Frame P)} {ctl : Control P}
    {accs : List Access} {eff e : List Effect} (h : applyControl env m st f callers ctl accs eff = .next n e)
    (hm : m.Plain) (hst : st.Plain) (out : ctl.outsideCopies = true) (inputs : ctl.readsInputs = false) :
    n.Plain := by
  have pass := passed out
  obtain ⟨result, mode⟩ := hst
  cases ctl with
  | goto next =>
    simp only [applyControl] at h
    cases h
    exact set hm ⟨result, mode⟩
  | call entry args dests resume =>
    simp only [applyControl] at h
    cases h
    refine set (counted (emit ?_ _ _) _ _) ⟨result, mode⟩
    exact remade hm rfl (hm.store.bind fun a ha => pass _ (List.mem_map.mpr ⟨a, ha, rfl⟩))
  | ret results =>
    cases callers <;> simp only [applyControl] at h
    all_goals repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h
         exact emit (finish hm _) _ _)
      | (cases h
         exact set (quiet hm (lifecycleWrite_strands (by assumption)) (.ofWrite (by assumption))
           (by intro v e; subst e; exact owned_plain _)) ⟨result, mode⟩)
      | (cases h
         refine set (quiet (m := Machine.dropActivation (m.emit st.id (activationEnd m f.act)) f.act) ?_
           (writePairs_strands (by assumption)) (.ofPairs (by assumption)) (by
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
    simp only [applyControl] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h
         refine set (counted (emit ?_ _ _) _ _) ⟨result, mode⟩
         exact remade hm rfl (hm.store.bind fun a ha => pass _ (List.mem_map.mpr ⟨a, ha, rfl⟩)))
  | start entry args dest next walk =>
    simp only [applyControl] at h
    cases h
    refine set (emit (counted ?_ _ _) _ _) ⟨result, mode⟩
    exact append hm rfl (hm.store.bind fun a ha => pass _ (List.mem_map.mpr ⟨a, ha, rfl⟩)) (new rfl rfl)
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
      exact set (noted (emit (inOrder _ _ members 0 _ (counted hm _ _) good) _ _) _ _ _) ⟨result, mode⟩
  | create kind walk v dest next =>
    simp only [applyControl] at h
    split at h
    · cases h
      exact set (counted (still hm (create_strands (by assumption)) (.ofCreate (by assumption))) _ _)
        ⟨result, mode⟩
    · cases h
  | share o dest next =>
    simp only [applyControl] at h
    split at h
    · cases h
      exact set (still hm (OwnStep.share_strands (by assumption)) (.ofShare (by assumption))) ⟨result, mode⟩
    · cases h
  | close handle dest next =>
    simp only [applyControl] at h
    split at h
    · cases h
      exact set (still hm (OwnStep.close_strands (by assumption)) (.ofClose (by assumption))) ⟨result, mode⟩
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
         exact set (still hm (OwnStep.begin_strands (by assumption)) (.ofBegin (by assumption)))
           ⟨result, True.intro⟩)
  | atomicEnd next =>
    simp only [applyControl] at h
    split at h
    · cases h
      exact set (still hm (OwnStep.complete_strands _ (by assumption)) (.ofComplete (by assumption)))
        ⟨result, mode⟩
    · cases h
  | host => cases inputs
  | input => cases inputs
  | endExecution fn args status =>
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
      exact set (still hm (release_strands (by assumption)) (.ofRelease (by assumption))) ⟨result, mode⟩
    · cases h
  | endOfLife o r =>
    simp only [pendingStep] at h
    split at h
    · cases h
      refine set (quiet hm (endOfLife_strands (by assumption)) (.ofLife (by assumption)) ?_) ⟨result, mode⟩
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
  rintro v ⟨i, _, x, hx, eq⟩
  exact (hm.strands x (List.mem_of_find?_eq_some hx)).1 v eq

variable [Code C P] {c : C} {env : Env}

private theorem own (rows : ∀ pt act, RowPlain (Code.rowAt c pt act)) {s : StrandId} {e : List Effect}
    (h : stepStrand c env m s = .next n e) (hm : m.Plain) : n.Plain := by
  obtain ⟨live, ⟨st, hs, active⟩, room⟩ := stepStrand_next_shape h
  have hst : st.Plain := hm.strands st (List.mem_of_find?_eq_some hs)
  simp only [stepStrand, live, hs, active, room, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · exact owed h hm hst
  · split at h
    · simp only [rowStep] at h
      split at h
      · cases h
      · rename_i f callers eq
        split at h
        · cases h
        · rename_i store evs ctl row
          obtain ⟨_, plain, out, inputs⟩ := (rows f.point f.act).checked _ _ _ _ _ hm.store row
          refine control h ?_ hst out inputs
          refine remade hm ?_ ?_
          · rw [Machine.noteClaims_strands, Machine.emit_strands]
          · rw [Machine.noteClaims_store, Machine.emit_store]
            exact plain
    · split at h
      · cases h
      · split at h
        · rename_i reduced
          split at h
          · rename_i results
            cases h
            have before : Machine.Plain _ :=
              still (emit hm _ _) (OwnStep.reduceCells_strands _ reduced) (.ofReduces reduced)
            have after := fun y ks => emit (joined before results) y ks
            refine set ?_ (goto ⟨hst.1, True.intro⟩)
            exact remade (after _ _) rfl ((after _ _).store.drops _)
          · cases h
        · cases h
    · rename_i eq
      have mode := hst.2
      have eq : st.mode = .host _ _ _ _ _ := eq
      rw [eq] at mode
      exact mode.elim
    · simp only [atomicStep] at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h
           exact set (emit hm _ _) ⟨hst.1, True.intro⟩)
        | (cases h
           exact set (emit hm _ _) (goto ⟨hst.1, True.intro⟩))
        | (cases h
           exact set hm ⟨hst.1, True.intro⟩)

private theorem produced {s : StrandId} (h : produceStep env m s = some n) (hm : m.Plain) : n.Plain := by
  unfold produceStep at h
  split at h
  · cases h
  · rename_i st hs
    have mode := (hm.strands st (List.mem_of_find?_eq_some hs)).2
    split at h
    · rename_i eq
      rw [eq] at mode
      exact mode.elim
    · cases h

private theorem start (caller : (Code.entryStart (P := P) c).CallerPlain) : (Machine.start c : Machine P).Plain := by
  refine ⟨fun r h found => ?_, fun st hst => ?_⟩
  · unfold Store.root? at found
    obtain ⟨⟨r', h'⟩, e, rfl⟩ := Option.map_eq_some_iff.mp found
    intro p hp
    obtain ⟨_, _, _, admits⟩ := Machine.start_selects (List.mem_of_find?_eq_some e) hp
    exact caller.admits admits
  · obtain rfl := List.mem_singleton.mp hst
    exact new rfl rfl

/-- Every reached machine is plain. -/
theorem plain (caller : (Code.entryStart (P := P) c).CallerPlain)
    (rows : ∀ pt act, RowPlain (Code.rowAt c pt act)) (reach : Reaches c env (Machine.start c) m) :
    m.Plain := by
  refine reaches_invariant (c := c) (env := env) (m₀ := Machine.start c) Machine.Plain (start caller) ?_ reach
  intro m n src _ hm step
  cases src with
  | terminate =>
    simp only [stepAt, terminateStep] at step
    repeat' split at step
    all_goals first
      | (cases step; done)
      | (cases step; exact keep hm rfl rfl)
  | host s =>
    simp only [stepAt] at step
    split at step
    · exact produced step hm
    · cases step
  | strand s =>
    have step : stepBy c env m s = some n := step
    obtain ⟨n', e, next⟩ := stepBy_next step
    simp only [stepBy, next] at step
    split at step
    · cases step
      exact keep (own rows next hm) rfl rfl
    · cases step

end CopiesUnnamed

/-- Where every row of a code is plain, and so is each name the entry's caller
gives a binding, no row a strand runs names a member's copy. -/
theorem copyNamesApart_of_plainRows [Code C P] {c : C} {env : Env} {m : Machine P}
    (caller : (Code.entryStart (P := P) c).CallerPlain)
    (rows : ∀ pt act, RowPlain (Code.rowAt c pt act)) (reach : Reaches c env (Machine.start c) m) (y : StrandId) :
    CopyNamesApart c m y := by
  intro st f fs store evs ctl _ _ _ _ run
  exact ((rows f.point f.act).checked _ _ _ _ _ (CopiesUnnamed.plain caller rows reach).store run).1

end Kernel
