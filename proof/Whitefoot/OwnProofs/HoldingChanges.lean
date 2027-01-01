module

public import Whitefoot.OwnProofs.ExitStacks

/-!
# Part L4: where a strand's holding changes (#1626)

The first of the four proofs of `StateRootsHeld` (#1585): the objects a
strand holds change when it acquires the objects, retries a call guard or
ends the statement [SHARE-3]. Acquisition can precede the effect while the
guard runs. Other strands retain their holdings in a realized sequential run.

`HoldingChangesAreLabelled` locates the open statement even under helper
frames. Retry restores the saved begin with a closed label. Statement end
advances the frame that was open. Both conclusions use `AtomicStackHolds`,
proved in `OwnProofs/ExitHolding.lean`.
-/

@[expose] public section


namespace Kernel
namespace HoldingChanges

open Strands

variable {Ty : Type} [DecidableEq Ty] {P : Type}

/-! ## Strands by identity -/

theorem strand_id {m : Machine P} {s : StrandId} {st : Strand P} (h : m.strand? s = some st) :
    st.id = s :=
  (strandAt_some (xs := m.strands) h).2

theorem strandAt_append_left {xs news : List (Strand P)} {i : StrandId} {y : Strand P}
    (h : strandAt xs i = some y) : strandAt (xs ++ news) i = some y :=
  FrameStep.find?_append_some h

theorem strandAt_append_right {xs news : List (Strand P)} {i : StrandId}
    (h : strandAt xs i = none) : strandAt (xs ++ news) i = strandAt news i :=
  FrameStep.find?_append_none h

/-- What the lookups of the strands `ys` a step leaves say of the strands `xs`
before it: strand `st` has become `st'`, every other strand there was is
kept, and a strand there was not holds nothing. -/
structure StrandsAfter (xs ys : List (Strand P)) (st st' : Strand P) : Prop where
  self : strandAt ys st.id = some st'
  others : ∀ t y, t ≠ st.id → strandAt xs t = some y → strandAt ys t = some y
  fresh : ∀ t y, strandAt xs t = none → strandAt ys t = some y → y.holding = []

theorem StrandsAfter.refl {xs : List (Strand P)} {st : Strand P} (hst : strandAt xs st.id = some st) :
    StrandsAfter xs xs st st where
  self := hst
  others := fun _ _ _ h => h
  fresh := fun t y hn hy => by rw [hn] at hy; cases hy

/-- The strands with `st` replaced by `st'` of its identity, and strands
that hold nothing appended. -/
theorem StrandsAfter.append {xs news : List (Strand P)} {st st' : Strand P}
    (hst : strandAt xs st.id = some st) (hid : st'.id = st.id)
    (hnews : ∀ y ∈ news, y.holding = []) :
    StrandsAfter xs (setL (xs ++ news) st') st st' where
  self := strandAt_setL_self (strandAt_append_left (news := news) hst) hid.symm
  others := by
    intro t y ht h
    apply strandAt_setL_other (strandAt_append_left (news := news) h)
    rw [(strandAt_some h).2, hid]
    exact ht
  fresh := by
    intro t y hnone hy
    have hxn : strandAt (xs ++ news) t = strandAt news t := strandAt_append_right hnone
    cases hz : strandAt news t with
    | none =>
      rw [strandAt_setL, hxn, hz] at hy
      simp at hy
    | some z =>
      have hzm := strandAt_some hz
      have hne : z.id ≠ st'.id := by
        intro heq
        have ht : t = st.id := by rw [← hzm.2, heq, hid]
        rw [ht, hst] at hnone
        cases hnone
      have hz' : strandAt (xs ++ news) t = some z := by rw [hxn, hz]
      have hy' := strandAt_setL_other (st := st') hz' hne
      rw [hy'] at hy
      have hyz : z = y := Option.some.inj hy
      rw [← hyz]
      exact hnews z hzm.1

theorem StrandsAfter.of_setL {xs ys : List (Strand P)} {st st' : Strand P}
    (hst : strandAt xs st.id = some st) (h : ys = setL xs st') (hid : st'.id = st.id) :
    StrandsAfter xs ys st st' := by
  subst h
  have := StrandsAfter.append (news := []) hst hid (by intro y hy; cases hy)
  rwa [List.append_nil] at this

/-! ## What a step does to a strand's holding -/

/-- Strand `st`, which waits at a begun atomic statement, takes the step at
which it acquires access. It holds the statement's objects and goes on
at the statement's next point `next`, the successor of the begin's node
(`AtomicWait`) [SHARE-3]. -/
def GuardAcquires (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty) (st st' : Strand P) : Prop :=
  ∃ (o : ObjId) (hd : Atomic) (seen : List (Held × Nat)) (next : P) (g : Frame P) (rest : List (Frame P)),
    st.mode = .atomic o hd seen next ∧ st.pending = [] ∧ st.holding = [] ∧ st.frames = g :: rest ∧
      AtomicWait prog nodeOf g next ∧
      st'.holding = hd.held o ∧ st'.mode = .run ∧ st'.frames = { g with point := next } :: rest

/-- Strand `st`, which runs the row of its top frame `f`, whose node's last
event ends the statement `x`, takes the step that completes the statement: it
holds no object and goes on at `n`, a node of the same function [SHARE-3]. -/
def StatementEnds (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty) (st st' : Strand P) : Prop :=
  ∃ (f : Frame P) (callers : List (Frame P)) (n : P) (fn j k : Nat) (b : Body Ty) (node : Node Ty)
    (x : String),
    st.mode = .run ∧ st.pending = [] ∧ st.frames = f :: callers ∧
      nodeOf f.point = some (fn, j) ∧ prog[fn]? = some b ∧ b.nodes[j]? = some node ∧
      node.evs.getLast? = some (Ev.atomicEnd x) ∧ nodeOf n = some (fn, k) ∧
      st'.holding = [] ∧ st'.mode = .run ∧ st'.frames = { f with point := n } :: callers

/-- Retry relinquishes the reservation and restores the saved begin. -/
def GuardRetries (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty) (st st' : Strand P) : Prop :=
  ∃ (a : GuardAttempt P) (p : Frame P) (ps : List (Frame P)),
    st.attempt = some a ∧ a.frames = p :: ps ∧ AtomicWait prog nodeOf p a.entry ∧
      st'.holding = [] ∧ st'.attempt = none ∧ st'.frames = a.frames ∧
      st'.mode = .atomic a.target a.header [] a.entry

/-- The strands `ys` after a step of `st`, which left it as `st'`: the lookups
(`StrandsAfter`) and the possible changes to its holdings. -/
def HoldingStep (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty) (xs ys : List (Strand P))
    (st : Strand P) : Prop :=
  ∃ st', StrandsAfter xs ys st st' ∧
    (st'.holding = st.holding ∨ GuardAcquires prog nodeOf st st' ∨
      StatementEnds prog nodeOf st st' ∨ GuardRetries prog nodeOf st st')

section
variable {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty} {xs ys : List (Strand P)}
  {st st' : Strand P}

omit [DecidableEq Ty] in
theorem HoldingStep.same (hst : strandAt xs st.id = some st) (h : ys = setL xs st')
    (hid : st'.id = st.id) (hold : st'.holding = st.holding) : HoldingStep prog nodeOf xs ys st :=
  ⟨st', StrandsAfter.of_setL hst h hid, .inl hold⟩

omit [DecidableEq Ty] in
theorem HoldingStep.unchanged (hst : strandAt xs st.id = some st) (h : ys = xs) :
    HoldingStep prog nodeOf xs ys st := by
  subst h
  exact ⟨st, StrandsAfter.refl hst, .inl rfl⟩

omit [DecidableEq Ty] in
theorem HoldingStep.start {S : Strand P} (hst : strandAt xs st.id = some st) (hS : S.holding = [])
    (h : ys = setL (xs ++ [S]) st') (hid : st'.id = st.id) (hold : st'.holding = st.holding) :
    HoldingStep prog nodeOf xs ys st := by
  subst h
  refine ⟨st', StrandsAfter.append hst hid ?_, .inl hold⟩
  intro y hy
  rw [List.mem_singleton.mp hy]
  exact hS

omit [DecidableEq Ty] in
theorem HoldingStep.takes (hst : strandAt xs st.id = some st) (h : ys = setL xs st')
    (hid : st'.id = st.id) (t : GuardAcquires prog nodeOf st st') : HoldingStep prog nodeOf xs ys st :=
  ⟨st', StrandsAfter.of_setL hst h hid, .inr (.inl t)⟩

omit [DecidableEq Ty] in
theorem HoldingStep.ends (hst : strandAt xs st.id = some st) (h : ys = setL xs st')
    (hid : st'.id = st.id) (t : StatementEnds prog nodeOf st st') : HoldingStep prog nodeOf xs ys st :=
  ⟨st', StrandsAfter.of_setL hst h hid, .inr (.inr (.inl t))⟩

omit [DecidableEq Ty] in
theorem HoldingStep.returned {tc : TypeCells Ty} {g : Frame P} {rest : List (Frame P)}
    {steps : Nat} {ws : List (ActId × List WindowExtent)}
    (hst : strandAt xs st.id = some st) (shape : ShapeL tc prog nodeOf xs) (mem : st ∈ xs)
    (stack : (lastFn nodeOf st.frames).isSome = true)
    (h : Resumes xs { st with frames := g :: rest, steps, windows := ws } ys) :
    HoldingStep prog nodeOf xs ys st := by
  cases h with
  | ordinary => exact HoldingStep.same hst rfl rfl rfl
  | success a active => exact HoldingStep.same hst rfl rfl rfl
  | retry a active _ _ privateOnly states turn _ _ =>
    rw [shape.keepContexts a privateOnly]
    obtain ⟨p, ps, eq, wait⟩ := ((shape.2.2 st mem).saved a active stack).wait
    exact ⟨_, StrandsAfter.of_setL hst rfl rfl,
      .inr (.inr (.inr ⟨a, p, ps, active, eq, wait, rfl, rfl, rfl, rfl⟩))⟩

end

/-! ## What a realized control says of a statement's end -/

/-- An end `controlMatches` admits ends a node whose last event ends a
statement. -/
theorem controlMatches_atomicEnd {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty}
    {cx : Ctx Ty} {fn : Nat} {val : Valuation} {st0 : AState Ty} {evs : List (Ev Ty)} {store : Store}
    {act : ActId} {n : P}
    (h : controlMatches cx fn prog nodeOf val st0 evs store act (.atomicEnd n) = true) :
    ∃ x, evs.getLast? = some (Ev.atomicEnd x) := by
  unfold controlMatches at h
  generalize nodeReleases cx st0 evs = r at h
  obtain ⟨rels, ends⟩ := r
  simp only [Bool.and_eq_true] at h
  obtain ⟨_, h2⟩ := h
  cases hl : evs.getLast? with
  | none => simp [hl] at h2
  | some e =>
    cases e
    case atomicEnd x => exact ⟨x, rfl⟩
    all_goals simp [hl] at h2

omit [DecidableEq Ty] in
/-- A node with an atomic begin or end is a node of a body with atomic
events. -/
theorem hasAtomic_of_begin {b : Body Ty} {j : Nat} {node : Node Ty} {x : String} {h : RPlace Ty}
    {gd : AtomicHead Ty}
    (hnd : b.nodes[j]? = some node) (he : Ev.atomicBegin x h gd ∈ node.evs) : b.hasAtomic = true := by
  unfold Body.hasAtomic
  rw [List.any_eq_true]
  exact ⟨node, List.mem_of_getElem? hnd, by rw [List.any_eq_true]; exact ⟨_, he, rfl⟩⟩

omit [DecidableEq Ty] in
theorem hasAtomic_of_end {b : Body Ty} {j : Nat} {node : Node Ty} {x : String}
    (hnd : b.nodes[j]? = some node) (he : Ev.atomicEnd x ∈ node.evs) : b.hasAtomic = true := by
  unfold Body.hasAtomic
  rw [List.any_eq_true]
  exact ⟨node, List.mem_of_getElem? hnd, by rw [List.any_eq_true]; exact ⟨_, he, rfl⟩⟩

/-! ## Every step -/

/-- A step of a strand from a machine a realized run reaches changes the
holding of strands only as `HoldingStep` says. -/
theorem step_holds {Ty : Type} [DecidableEq Ty] {C : Type} [Code C P] {R : SeqRun C P Ty}
    {on : Machine P → Prop} {over : Machine P → StepSource → Machine P → Prop}
    (hreal : R.RealizesOn on over)
    {m m₂ : Machine P} {s : StrandId} {e : List Effect}
    (hrm : R.At m) (hsh : StrandsShape R.tc R.prog R.nodeOf m)
    (hss : stepStrand R.code R.env m s = .next m₂ e)
    (here : R.At m → on m := by realized_here) :
    ∃ st, m.strand? s = some st ∧ HoldingStep R.prog R.nodeOf m.strands m₂.strands st := by
  obtain ⟨hend, ⟨st, hs, hcomp⟩, hexh⟩ := stepStrand_next_shape hss
  refine ⟨st, hs, ?_⟩
  have hst : strandAt m.strands st.id = some st := by
    rw [(strandAt_some (xs := m.strands) hs).2]
    exact hs
  have hmem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have hshape := hsh.2.2 st hmem
  cases hp : st.pending with
  | cons p rest =>
    rw [stepStrand_pending hend hs hcomp hexh hp] at hss
    cases p with
    | release q walk =>
      cases hr : release walk m st.id q with
      | error err => simp [pendingStep, hr] at hss
      | ok res =>
        obtain ⟨m₃, pend⟩ := res
        simp only [pendingStep, hr] at hss
        cases hss
        rw [setStrand_strands, release_strands hr]
        exact HoldingStep.same hst rfl rfl rfl
    | endOfLife o recv =>
      cases hr : endOfLife m st.id o recv with
      | error err => simp [pendingStep, hr] at hss
      | ok res =>
        obtain ⟨m₃, pend⟩ := res
        simp only [pendingStep, hr] at hss
        cases hss
        rw [setStrand_strands, endOfLife_strands hr]
        exact HoldingStep.same hst rfl rfl rfl
    | drop act =>
      simp only [pendingStep] at hss
      split at hss
      · cases hss
      · cases hss
        simp only [setStrand_strands, Machine.dropActivation, Machine.dropActivations,
          Machine.emit_strands]
        exact HoldingStep.same hst rfl rfl rfl
  | nil =>
    rcases hshape.mode with hmode | ⟨g, rest, ids, next, hfr, hmode, hjoin⟩ |
        ⟨g, rest, o, hd, seen, next, hfr, hmode, hh0, hwait⟩ |
        ⟨g, rest, k, dest, writes, produced, hfr, hmode⟩
    · rw [stepStrand_row hend hs hcomp hexh hp hmode] at hss
      have hreach : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
      unfold rowStep at hss
      rw [hreach] at hss
      cases hfr : st.frames with
      | nil => simp [hfr] at hss
      | cons f callers =>
        cases hex : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] with
        | stuck why => simp [hfr, hex] at hss
        | ok store evs ctl =>
          have hrun : R.Running m s st f := ⟨⟨hrm, hrm.busy_row hex, hrm.calm hexh⟩, hend, hs, hp, hmode, callers, hfr⟩
          have admitted := admitted_control hreal hrun hex
          simp only [hfr, hex] at hss
          obtain ⟨M1, accs, eff, pendingWindows, hM1s, hss⟩ : ∃ (M1 : Machine P) (accs : List Access)
              (eff : List Effect) (pendingWindows : List (ActId × List WindowExtent)), M1.strands = m.strands ∧
              applyControl R.env M1 { st with frames := f :: callers, steps := st.steps + 1, windows := pendingWindows } f callers
                ctl accs eff = .next m₂ e :=
            ⟨_, _, _, _, by simp only [Machine.noteClaims_strands, Machine.emit_strands], hss⟩
          cases ctl with
          | goto n =>
            have h2 := goto_strands hss
            rw [hM1s] at h2
            exact HoldingStep.same hst h2 rfl rfl
          | scopeExit es rs n =>
            obtain ⟨ps, h2⟩ := scopeExit_strands hss
            rw [hM1s] at h2
            exact HoldingStep.same hst h2 rfl rfl
          | call entry args dests resume =>
            have h2 := call_strands hss
            rw [hM1s] at h2
            exact HoldingStep.same hst h2 rfl rfl
          | ret r =>
            rcases ret_strands hss with h2 | ⟨hcn, res, hres, h2⟩ | ⟨_, unbound, walk, h2⟩ |
                ⟨g, rest, hcn, h2⟩
            · exact HoldingStep.unchanged hst (h2.trans hM1s)
            · rw [hM1s] at h2
              exact HoldingStep.same hst h2 rfl rfl
            · rw [hM1s] at h2
              exact HoldingStep.same hst h2 rfl rfl
            · rw [hM1s] at h2
              have live : (lastFn R.nodeOf st.frames).isSome = true := by
                have ok := hshape.frames
                rw [hfr] at ok ⊢
                exact lastFn_present ok
              exact HoldingStep.returned hst hsh hmem live h2
          | create kind w v dest n =>
            have h2 := ctlCreate_strands hss
            rw [hM1s] at h2
            exact HoldingStep.same hst h2 rfl rfl
          | start entry args dest n walk =>
            obtain ⟨S, h2, hSid, hSfr, hSres, hSmode, hScomp, hSresult, hSred, hSwit, hShold⟩ :=
              start_strands hss
            rw [hM1s] at h2
            exact HoldingStep.start hst hShold h2 rfl rfl
          | join n =>
            have h2 := join_strands hss
            rw [hM1s] at h2
            exact HoldingStep.same hst h2 rfl rfl
          | joinOne dest n =>
            obtain ⟨i, y, hi, hy, hyr, h2⟩ := joinOne_strands hss
            rw [hM1s] at h2
            exact HoldingStep.same hst h2 rfl rfl
          | share o dest n =>
            have h2 := ctlShare_strands hss
            rw [hM1s] at h2
            exact HoldingStep.same hst h2 rfl rfl
          | close handle dest n =>
            obtain ⟨_, _, _, _, h2⟩ := ctlClose_strands hss
            rw [hM1s] at h2
            exact HoldingStep.same hst h2 rfl rfl
          | atomicBegin o hd n =>
            obtain ⟨hh0, h2⟩ := ctlAtomicBegin_strands hss
            rw [hM1s] at h2
            exact HoldingStep.same hst h2 rfl rfl
          | atomicEnd n =>
            obtain ⟨fn, j, hfn, hrz⟩ := source_of_control hreal hrun hex rfl
            rw [hex] at hrz
            obtain ⟨cx, st0, node, hat, hacts, _⟩ := stepRealizes_ok hrz
            obtain ⟨b, hb, _, hnd, rfl⟩ := nodeAt?_some hat
            unfold stepActs at hacts
            simp only [Bool.and_eq_true] at hacts
            have hcm := hacts.2
            obtain ⟨k, hn⟩ := controlMatches_stays hnd hcm
            obtain ⟨x, hl⟩ := controlMatches_atomicEnd hcm
            obtain ⟨ps, h2⟩ := ctlAtomicEnd_strands hss
            rw [hM1s] at h2
            exact HoldingStep.ends hst h2 rfl
              ⟨f, callers, n, fn, j, k, b, node, x, hmode, hp, hfr, hfn, hb, hnd, hl, hn, rfl, hmode, rfl⟩
          | input dest n =>
            have h2 := ctlInput_strands hss
            rw [hM1s] at h2
            exact HoldingStep.same hst h2 rfl rfl
          | host name args waits dest writes n =>
            obtain ⟨mode, h2, _⟩ := ctlHost_strands hss
            rw [hM1s] at h2
            exact HoldingStep.same hst h2 rfl rfl
          | endExecution name args status dest =>
            exact HoldingStep.unchanged hst ((ctlEnd_strands hss).trans hM1s)
          | tail entry args rel =>
            have h2 := tail_strands hss
            rw [hM1s] at h2
            exact HoldingStep.same hst h2 rfl rfl
          | overlap => simp [Control.realizable, Control.concurrent] at admitted
    · obtain ⟨st', h2, hid, hres, hred, hwit, hhold, hcp, hrs, hmd, hfr'⟩ :=
        joining_strands hend hs hcomp hexh hp hmode hfr hss
      exact HoldingStep.same hst h2 hid hhold
    · obtain ⟨st', h2, hid, hres, hred, hwit, hcp, hrs, hcase⟩ :=
        atomic_strands hend hs hcomp hexh hp hmode hfr hss
      rcases hcase with ⟨hh, hf', seen', hmd⟩ | ⟨hh, hmd, hf'⟩
      · exact HoldingStep.same hst h2 hid hh
      · exact HoldingStep.takes hst h2 hid
          ⟨o, hd, seen, next, g, rest, hmode, hp, hh0, hfr, hwait, hh, hmd, hf'⟩
    · exact HoldingStep.same hst (resumed_strands hend hs hcomp hexh hp hfr hmode hss) rfl rfl

/-! ## The labels of the stacks -/

/-- Frame `f` is at a node of a body with atomic events whose label on entry
says statement `x` is open (`some y`), or none is open (`none`). -/
def opensAt {C P Ty : Type} (R : SeqRun C P Ty) (f : Frame P) (x : Option String) : Prop :=
  ∃ (fn j : Nat) (b : Body Ty), R.nodeOf f.point = some (fn, j) ∧ R.prog[fn]? = some b ∧
    b.hasAtomic = true ∧ (b.opensOnEntry[j]?).bind id = some x

/-- The bindings of the statement on `x` of frame `f`'s function name the
objects `objs`, and each of these is one of theirs. -/
def NamesHeld {C P Ty : Type} (R : SeqRun C P Ty) (store : Store) (f : Frame P) (x : String)
    (objs : List ObjId) : Prop :=
  ∃ (fn j : Nat) (b : Body Ty), R.nodeOf f.point = some (fn, j) ∧ R.prog[fn]? = some b ∧
    ExitFacts.NamesAll store f.act x (b.statementBinders x) objs

/-- What a stack that accounts for some objects says of its top frame: a
frame of a library body, at a point without a node, passes them down; in a
body without atomic events it passes the objects down; a closed frame passes
them down; an open frame accounts for the objects its statement's bindings
name and leaves none for the frames below. -/
theorem stackHolding_cons {C P Ty : Type} {R : SeqRun C P Ty} {store : Store} {f : Frame P}
    {rest : List (Frame P)} {objs : List ObjId}
    (h : ExitFacts.stackHolding R store (f :: rest) objs) :
    (R.nodeOf f.point = none ∧ ExitFacts.stackHolding R store rest objs) ∨
    ∃ (fn j : Nat) (b : Body Ty), R.nodeOf f.point = some (fn, j) ∧ R.prog[fn]? = some b ∧
      ((b.hasAtomic = false ∧ ExitFacts.stackHolding R store rest objs) ∨
        (b.hasAtomic = true ∧ (b.opensOnEntry[j]?).bind id = some none ∧
          ExitFacts.stackHolding R store rest objs) ∨
        ∃ x : String, b.hasAtomic = true ∧ (b.opensOnEntry[j]?).bind id = some (some x) ∧
          ExitFacts.NamesAll store f.act x (b.statementBinders x) objs ∧ ExitFacts.stackHolding R store rest []) := by
  rcases h with library | ⟨fn, j, b, hn, hb, h⟩
  · exact .inl library
  refine .inr ⟨fn, j, b, hn, hb, ?_⟩
  cases hA : b.hasAtomic with
  | false =>
    simp only [hA, Bool.false_eq_true, ↓reduceIte] at h
    exact .inl ⟨rfl, h⟩
  | true =>
    cases hl : (b.opensOnEntry[j]?).bind id with
    | none => simp only [hA, ↓reduceIte, hl] at h
    | some y =>
      cases y with
      | none =>
        simp only [hA, ↓reduceIte, hl] at h
        exact .inr (.inl ⟨rfl, rfl, h⟩)
      | some x =>
        simp only [hA, ↓reduceIte, hl] at h
        exact .inr (.inr ⟨x, rfl, rfl, h⟩)

/-- The same of a top frame at a known node. -/
theorem stackHolding_node {C P Ty : Type} {R : SeqRun C P Ty} {store : Store} {f : Frame P}
    {rest : List (Frame P)} {objs : List ObjId} {fn j : Nat} {b : Body Ty}
    (h : ExitFacts.stackHolding R store (f :: rest) objs)
    (point : R.nodeOf f.point = some (fn, j)) (body : R.prog[fn]? = some b) :
    (b.hasAtomic = false ∧ ExitFacts.stackHolding R store rest objs) ∨
      (b.hasAtomic = true ∧ (b.opensOnEntry[j]?).bind id = some none ∧
        ExitFacts.stackHolding R store rest objs) ∨
      ∃ x : String, b.hasAtomic = true ∧ (b.opensOnEntry[j]?).bind id = some (some x) ∧
        ExitFacts.NamesAll store f.act x (b.statementBinders x) objs ∧ ExitFacts.stackHolding R store rest [] := by
  rcases stackHolding_cons h with ⟨absent, _⟩ | ⟨fn', j', b', hn, hb, c⟩
  · exact nomatch absent.symm.trans point
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (point.symm.trans hn))
  obtain rfl := Option.some.inj (body.symm.trans hb)
  exact c

omit [DecidableEq Ty] in
/-- A statement holds an object: its target. -/
theorem holds_target {store : Store} {act : ActId} {b : Body Ty} {x : String} {objs : List ObjId}
    (h : ExitFacts.NamesAll store act x (b.statementBinders x) objs) :
    ∃ o ∈ objs, store.root? (.binding act x) = some (.ref ⟨.state o, []⟩) :=
  h.each x (b.target_binder x)

omit [DecidableEq Ty] in
/-- The objects the bindings of the statement open on entry to a node name are
those whose states are open there. -/
theorem open_state {store : Store} {act : ActId} {b : Body Ty} {j : Nat} {x : String} {objs : List ObjId}
    (label : (b.opensOnEntry[j]?).bind id = some (some x))
    (h : ExitFacts.NamesAll store act x (b.statementBinders x) objs) {o : ObjId} (mem : o ∈ objs) :
    (⟨.state o, []⟩ : Place) ∈ b.openState j store act := by
  obtain ⟨y, hy, saved⟩ := h.all o mem
  unfold Body.openState
  rw [Body.openBinders_of_label label]
  refine List.mem_filterMap.mpr ⟨y, hy, ?_⟩
  unfold boundState
  rw [saved]

/-- Frames that account for no object in one store account for none in any
store: no frame of such a stack is open, so every object a stack of the same
frames accounts for is none. -/
theorem stackHolding_empty {C P Ty : Type} (R : SeqRun C P Ty) {s1 s2 : Store}
    (fs : List (Frame P)) :
    ∀ (objs : List ObjId), ExitFacts.stackHolding R s2 fs [] → ExitFacts.stackHolding R s1 fs objs →
      objs = [] := by
  induction fs with
  | nil => intro objs _ h; exact h
  | cons f rest ih =>
    intro objs h2 h1
    rcases stackHolding_cons h2 with ⟨absent, k2⟩ | ⟨fn, j, b, hn, hb, c2⟩
    · rcases stackHolding_cons h1 with ⟨_, k1⟩ | ⟨_, _, _, hn1, _⟩
      · exact ih objs k2 k1
      · exact nomatch absent.symm.trans hn1
    have c1 := stackHolding_node h1 hn hb
    rcases c2 with ⟨hA2, k2⟩ | ⟨hA2, hl2, k2⟩ | ⟨x, hA2, hl2, names, _⟩
    · rcases c1 with ⟨_, k1⟩ | ⟨hA1, _⟩ | ⟨x, hA1, _⟩
      · exact ih objs k2 k1
      · rw [hA2] at hA1; cases hA1
      · rw [hA2] at hA1; cases hA1
    · rcases c1 with ⟨hA1, _⟩ | ⟨_, _, k1⟩ | ⟨x, _, hl1, _⟩
      · rw [hA2] at hA1; cases hA1
      · exact ih objs k2 k1
      · rw [hl2] at hl1; cases hl1
    · obtain ⟨_, bad, _⟩ := holds_target names
      cases bad

theorem stackHolding_open {C P Ty : Type} {R : SeqRun C P Ty} {store : Store}
    {fs : List (Frame P)} {objs : List ObjId}
    (h : ExitFacts.stackHolding R store fs objs) (nonempty : objs ≠ []) :
    ∃ f ∈ fs, ∃ x, opensAt R f (some x) ∧ NamesHeld R store f x objs := by
  induction fs with
  | nil => exact False.elim (nonempty h)
  | cons f rest ih =>
    have below (tail : ExitFacts.stackHolding R store rest objs) :
        ∃ p ∈ f :: rest, ∃ x, opensAt R p (some x) ∧ NamesHeld R store p x objs := by
      obtain ⟨p, mem, label⟩ := ih tail
      exact ⟨p, List.mem_cons_of_mem _ mem, label⟩
    rcases stackHolding_cons h with ⟨_, tail⟩ | ⟨fn, j, b, hn, hb, c⟩
    · exact below tail
    rcases c with ⟨_, tail⟩ | ⟨_, _, tail⟩ | ⟨x, hat, label, names, _⟩
    · exact below tail
    · exact below tail
    · exact ⟨f, List.mem_cons_self, x, ⟨_, _, _, hn, hb, hat, label⟩, ⟨_, _, _, hn, hb, names⟩⟩

end HoldingChanges

/-! ## The two statements -/

/-- A step of strand `s` of a machine a realized run reaches changes what the
strands hold only as follows. The strand that takes the step goes on holding
what it held, or, on acquisition, holds the statement's objects, or,
on retry or statement end, holds nothing. Every
other strand holds what it held, and a strand the step starts holds nothing
[SHARE-3]. -/
def HoldingChangePoints : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P)
    (s : StrandId) (st : Strand P),
    R.Reached m → m.strand? s = some st → stepBy R.code R.env m s = some m' →
    (∃ st', m'.strand? s = some st' ∧
      (st'.holding = st.holding ∨ HoldingChanges.GuardAcquires R.prog R.nodeOf st st' ∨
        HoldingChanges.StatementEnds R.prog R.nodeOf st st' ∨ HoldingChanges.GuardRetries R.prog R.nodeOf st st')) ∧
    (∀ t other, t ≠ s → m.strand? t = some other →
      ∃ other', m'.strand? t = some other' ∧ other'.holding = other.holding) ∧
    (∀ t new, m.strand? t = none → m'.strand? t = some new → new.holding = [])

/-- Where a step changes a strand's holding, the labels of the stacks say
which statement is open, and the open statement's bindings name the held
objects [SHARE-2, SHARE-3]. With `AtomicStackHolds`, which accounts for a
strand's holding by the open label of its frames and the bindings of the
statement they name, as a premise: on acquisition, the frame
the strand goes on in is labelled with an open statement `x` whose bindings
name the objects' states and no frame below it is open; where the statement
ends, the frame that ends it is labelled with the open statement, whose
bindings name the objects, and the frame it goes on in is labelled closed. On retry the restored begin is closed. -/
def HoldingChangesAreLabelled : Prop :=
  AtomicStackHolds →
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P)
    (s : StrandId) (st st' : Strand P),
    R.Reached m → R.Reached m' → m.strand? s = some st → stepBy R.code R.env m s = some m' → m'.ended = none →
    m'.strand? s = some st' →
    (st.holding = [] → st'.holding ≠ [] →
      ∃ (g : Frame P) (rest : List (Frame P)) (x : String), st'.frames = g :: rest ∧
        HoldingChanges.opensAt R g (some x) ∧
        HoldingChanges.NamesHeld R m'.store g x st'.holding ∧
        ExitFacts.stackHolding R m'.store rest []) ∧
    (st.holding ≠ [] → st'.holding = [] →
      (∃ (f : Frame P) (callers : List (Frame P)) (n : P) (x : String),
        st.frames = f :: callers ∧ st'.frames = { f with point := n } :: callers ∧
        HoldingChanges.opensAt R f (some x) ∧
        HoldingChanges.NamesHeld R m.store f x st.holding ∧
        HoldingChanges.opensAt R { f with point := n } none) ∨
      (HoldingChanges.GuardRetries R.prog R.nodeOf st st' ∧
        (∃ f ∈ st.frames, ∃ x, HoldingChanges.opensAt R f (some x) ∧
          HoldingChanges.NamesHeld R m.store f x st.holding) ∧
        ∃ p ps, st'.frames = p :: ps ∧ HoldingChanges.opensAt R p none ∧
          ExitFacts.stackHolding R m'.store ps []))

open HoldingChanges in
theorem holdingChangePoints : HoldingChangePoints := by
  intro C P Ty _ _ R m m' s st hrm hs hstep
  obtain ⟨hreal, _, hreach, _⟩ := hrm
  have hsh := reached_strands hreal hreach
  obtain ⟨m₂, e, hss⟩ := stepBy_next hstep
  have hm' : m' = commit m₂ e := by
    unfold stepBy at hstep
    simp only [hss] at hstep
    split at hstep
    · exact (Option.some.inj hstep).symm
    · cases hstep
  subst hm'
  obtain ⟨st1, hs1, st', hlook, hcase⟩ := step_holds hreal hreach hsh hss
  have e1 : st1 = st := Option.some.inj (hs1.symm.trans hs)
  rw [e1] at hlook hcase
  have hsid : st.id = s := strand_id hs
  refine ⟨⟨st', ?_, hcase⟩, ?_, ?_⟩
  · have := hlook.self
    rwa [hsid] at this
  · intro t other ht ho
    exact ⟨other, hlook.others t other (by rw [hsid]; exact ht) ho, rfl⟩
  · intro t new hn hn'
    exact hlook.fresh t new hn hn'

open HoldingChanges in
theorem holdingChangesAreLabelled : HoldingChangesAreLabelled := by
  intro hasl C P Ty _ _ R m m' s st st' hrm hrm' hs hstep hend' hs'
  obtain ⟨⟨st1, hs1, hcase⟩, _, _⟩ := holdingChangePoints C P Ty R m m' s st hrm hs hstep
  have e1 : st1 = st' := Option.some.inj (hs1.symm.trans hs')
  rw [e1] at hcase
  obtain ⟨_, _, hn⟩ := stepBy_next hstep
  obtain ⟨hend, _, _⟩ := stepStrand_next_shape hn
  have A := hasl C P Ty R m s st hrm hend hs
  have A' := hasl C P Ty R m' s st' hrm' hend' hs'
  have hA := A.1
  have hA' := A'.1
  refine ⟨?_, ?_⟩
  · -- acquisition
    intro h0 h1
    rcases hcase with hsame | ⟨o1, hd, seen, next, g, rest, hmode, hpend, hh0, hfr, hwait, hh1, hmd, hfr'⟩ |
        ⟨f, callers, n, fn, j, k, b, node, x, hmode, hpend, hfr, hfn, hb, hnd, hl, hn', hh1, hmd, hfr'⟩ | retry
    · exact absurd (hsame.trans h0) h1
    · rw [hfr, h0] at hA
      rw [hfr'] at hA'
      have hrest : ExitFacts.stackHolding R m.store rest [] := by
        rcases stackHolding_cons hA with ⟨_, k0⟩ | ⟨_, _, _, _, _, c0⟩
        · exact k0
        rcases c0 with ⟨_, k0⟩ | ⟨_, _, k0⟩ | ⟨x0, _, _, names, _⟩
        · exact k0
        · exact k0
        · obtain ⟨_, bad, _⟩ := holds_target names
          cases bad
      obtain ⟨fnw, jw, bw, nodew, hgw, hb1, hndw, ⟨kw, hn1, _⟩, xw, hw, gdw, hlw⟩ := hwait
      have c1 := stackHolding_node hA' hn1 hb1
      have hat := hasAtomic_of_begin hndw (Ev.mem_of_getLast? hlw)
      rcases c1 with ⟨hA2, _⟩ | ⟨_, _, k1⟩ | ⟨x1, hA3, hlab, names, hrest'⟩
      · rw [hat] at hA2
        cases hA2
      · exact absurd (stackHolding_empty R rest _ hrest k1) h1
      · exact ⟨{ g with point := next }, rest, x1, hfr', ⟨_, _, _, hn1, hb1, hA3, hlab⟩, ⟨_, _, _, hn1, hb1, names⟩,
          hrest'⟩
    · exact absurd hh1 h1
    · obtain ⟨_, _, _, _, _, _, empty, _⟩ := retry
      exact absurd empty h1
  · -- statement end or retry
    intro h0 h1
    rcases hcase with hsame | ⟨o1, hd, seen, next, g, rest, hmode, hpend, hh0, hfr, hwait, hh1, hmd, hfr'⟩ |
        ⟨f, callers, n, fn, j, k, b, node, x, hmode, hpend, hfr, hfn, hb, hnd, hl, hn', hh1, hmd, hfr'⟩ | retry
    · exact absurd (hsame.symm.trans h1) h0
    · exact absurd hh0 h0
    · left
      rw [hfr] at hA
      rw [hfr', h1] at hA'
      have hat := hasAtomic_of_end hnd (Ev.mem_of_getLast? hl)
      have c1 := stackHolding_node hA' hn' hb
      have c0 := stackHolding_node hA hfn hb
      rcases c1 with ⟨hA2, _⟩ | ⟨_, hlab, kc⟩ | ⟨x2, _, _, names2, _⟩
      · rw [hat] at hA2
        cases hA2
      · rcases c0 with ⟨hA0, _⟩ | ⟨_, _, kc0⟩ | ⟨x3, hA0, hlab0, names0, _⟩
        · rw [hat] at hA0
          cases hA0
        · exact absurd (stackHolding_empty R callers _ kc kc0) h0
        · exact ⟨f, callers, n, x3, hfr, hfr', ⟨_, _, _, hfn, hb, hA0, hlab0⟩, ⟨_, _, _, hfn, hb, names0⟩,
            ⟨_, _, _, hn', hb, hat, hlab⟩⟩
      · obtain ⟨_, bad, _⟩ := holds_target names2
        cases bad
    · refine .inr ⟨retry, stackHolding_open hA h0, ?_⟩
      obtain ⟨a, p, ps, _, stack, wait, _, _, frames, _⟩ := retry
      obtain ⟨fn, j, b, node, hn, hb, hnd, _, x, _, _, hl⟩ := wait
      rw [frames, stack, h1] at hA'
      have hat := hasAtomic_of_begin hnd (Ev.mem_of_getLast? hl)
      rcases stackHolding_node hA' hn hb with ⟨off, _⟩ | ⟨_, label, tail⟩ | ⟨_, _, _, names, _⟩
      · rw [hat] at off
        cases off
      · exact ⟨p, ps, frames.trans stack, ⟨_, _, _, hn, hb, hat, label⟩, tail⟩
      · obtain ⟨_, bad, _⟩ := holds_target names
        cases bad

end Kernel
