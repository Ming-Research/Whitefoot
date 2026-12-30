import Whitefoot.OwnProofs.ExitFacts
import Whitefoot.OwnProofs.Store
import Whitefoot.OwnProofs.NodeAcceptance
import Whitefoot.OwnProofs.RowSteps
import Whitefoot.OwnProofs.StartStore
import Whitefoot.OwnProofs.Joins
import Whitefoot.OwnProofs.Consequences
import Whitefoot.RelProofs
import Std.Data.String.ToNat

/-!
# Part L4, block D, part 3: steps within a function and data shared with creation

Lemmas that block D's proofs of `GotoStepAgrees` and of `CreateStepAgrees`
(`OwnProofs/RowStepsAgree.lean`) read: the machine a realized row step leaves,
in terms of the machine just after its row (`Machine.afterRow`), after a step
that goes on at a node (`goto_machine`) and after a creation
(`create_machine`, `create_ok_store`); that a strand without redirections
reaches each place itself (`Strand.reached_nil`); the analysis's state at a
running frame's node (`stateAt_running`); that the declared types of a
stack's roots, a waiting frame's hold on what the frame above writes and the
waiting frames' agreement do not change when the running frame moves within
its function (`stackRootTy_point`, `waitsHeldAt_point`,
`suspendedAgree_point`); and the valuations of the running and the waiting
frames across the step (`frameAgreesAt_of_valued`, `suspendedAgree_after`).

`NodeEntry` says what the state on entry to a body holds of its parameters,
and where a goto goes on. A populated root's activation exists
(`RootsExist`), so reading a value at a reference target also establishes
that the target exists.
-/

namespace Kernel

variable {kw : ReadWidths}

section
variable {P : Type}

/-- Appending events to the trace keeps whether the machine records them. -/
theorem Machine.emit_record (m : Machine P) (s : StrandId) (ks : List EvKind) :
    (m.emit s ks).record = m.record := by
  unfold Machine.emit
  split <;> rfl

/-- Counting the claims of one-word cells keeps whether the machine records
its events. -/
theorem Machine.noteClaims_record : ∀ (accs : List Access) (m : Machine P),
    (m.noteClaims accs).record = m.record
  | [], _ => rfl
  | a :: as, m => by
    have ih := Machine.noteClaims_record as
    unfold Machine.noteClaims at ih ⊢
    rw [List.foldl_cons, ih]
    split <;> (try split) <;> rfl

/-- Appending events to the trace keeps what each origin has used. -/
theorem Machine.emit_origins (m : Machine P) (s : StrandId) (ks : List EvKind) :
    (m.emit s ks).origins = m.origins := by
  unfold Machine.emit
  split <;> rfl

/-- Counting the claims of one-word cells keeps what each origin has used. -/
theorem Machine.noteClaims_origins : ∀ (accs : List Access) (m : Machine P),
    (m.noteClaims accs).origins = m.origins
  | [], _ => rfl
  | a :: as, m => by
    have ih := Machine.noteClaims_origins as
    unfold Machine.noteClaims at ih ⊢
    rw [List.foldl_cons, ih]
    split <;> (try split) <;> rfl

/-- The control receives the row's physical claims and its attributed events.
For a row without a boundary this reduces to the ordinary row machine. -/
def Machine.afterStampedRow (m : Machine P) (s : StrandId) (store : Store)
    (evs : List RowEvent) (w : WindowStamp) : Machine P :=
  match w.boundary with
  | none => m.afterRow s store evs
  | some _ => (({ m with store } : Machine P).emit s (w.kinds evs)).noteClaims (RowEvent.accesses evs)

theorem Machine.afterStampedRow_eq (m : Machine P) (s : StrandId) (store : Store)
    (evs : List RowEvent) (w : WindowStamp) :
    m.afterStampedRow s store evs w =
      (({ m with store } : Machine P).emit s (w.kinds evs)).noteClaims (RowEvent.accesses evs) := by
  obtain ⟨boundary, waiting⟩ := w
  cases boundary with
  | some => rfl
  | none =>
    have same : (WindowStamp.mk none waiting).kind = RowEvent.toEvKind := by
      funext e
      cases e with
      | refBind => rfl
      | access a v =>
        obtain ⟨kind, place, claim, update, deferred⟩ := a
        cases kind <;> rfl
    simp [Machine.afterStampedRow, Machine.afterRow, WindowStamp.kinds, same]

theorem Machine.afterStampedRow_counts (m : Machine P) (s : StrandId) (store : Store)
    (evs : List RowEvent) (w : WindowStamp) (o : StrandId) :
    (m.afterStampedRow s store evs w).counts o = m.counts o := by
  rw [Machine.afterStampedRow_eq]
  simp only [Machine.counts, Machine.noteClaims_origins, Machine.emit_origins]

/-- The machine just after a row keeps what each origin has used. -/
theorem Machine.afterRow_counts (m : Machine P) (s : StrandId) (store : Store) (evs : List RowEvent)
    (o : StrandId) : (m.afterRow s store evs).counts o = m.counts o := by
  simp only [Machine.counts, Machine.afterRow, Machine.noteClaims_origins, Machine.emit_origins]

/-- The machine just after a row holds the row's store. -/
theorem Machine.afterRow_store (m : Machine P) (s : StrandId) (store : Store) (evs : List RowEvent) :
    (m.afterRow s store evs).store = store := by
  simp only [Machine.afterRow, Machine.noteClaims_store, Machine.emit_store]

/-- The machine just after a row keeps its strands. -/
theorem Machine.afterRow_strands (m : Machine P) (s : StrandId) (store : Store) (evs : List RowEvent) :
    (m.afterRow s store evs).strands = m.strands := by
  simp only [Machine.afterRow, Machine.noteClaims_strands, Machine.emit_strands]

/-- The machine just after a row keeps whether it records its events. -/
theorem Machine.afterRow_record (m : Machine P) (s : StrandId) (store : Store) (evs : List RowEvent) :
    (m.afterRow s store evs).record = m.record := by
  simp only [Machine.afterRow, Machine.noteClaims_record, Machine.emit_record]

/-- The strand a machine finds by an identity has that identity. -/
theorem strand?_id {m : Machine P} {s : StrandId} {st : Strand P} (h : m.strand? s = some st) : st.id = s := by
  have h₁ : m.strands.find? (·.id == s) = some st := h
  have h₂ := List.find?_some h₁
  simpa using h₂

/-- A strand that redirects nothing reaches each place itself. -/
theorem Strand.reached_nil {st : Strand P} (h : st.redirect = []) (p : Place) : st.reached p = p := by
  have hr : st.reach.redirect = [] := by
    unfold Strand.reach
    split <;> exact h
  show p.redirectBy st.reach.redirect = p
  rw [hr]
  all_goals first
    | rfl
    | simp [Place.redirectBy]

/-! ## A populated binding belongs to an activation that still exists -/

def RootsExist (s : Store) : Prop :=
  ∀ r h, (r, h) ∈ s.roots → s.rootExists r = true

namespace RootsExist

variable {s t : Store} {r : Root} {w : Option Held} {p : Place}
  {m m' : Machine P} {id : StrandId} {pend : List Pending}

theorem set (hs : RootsExist s) (hr : ∀ h, w = some h → s.rootExists r = true) :
    RootsExist (s.setRoot r w) := by
  intro q v hv
  cases w with
  | none => exact hs q v (List.mem_filter.mp hv).1
  | some h =>
    rcases List.mem_cons.mp hv with e | hmem
    · cases e
      exact hr _ rfl
    · exact hs q v (List.mem_filter.mp hmem).1

theorem put (hs : RootsExist s) (hr : s.rootExists p.root = true) (hp : s.put p w = some t) :
    RootsExist t := by
  have ok : ∀ w, RootsExist (s.setRoot p.root w) := fun _ => hs.set (fun _ _ => hr)
  simp only [Store.put] at hp
  split at hp
  · cases hp; exact ok _
  · split at hp
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hp; exact ok _
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hp; exact ok _
    · cases hp

theorem of_access {a : Access} {holding : List ObjId} (hs : RootsExist s)
    (hd : a.defined s holding = true) (hp : s.put a.place w = some t) : RootsExist t := by
  simp only [Access.defined, Store.placeExists, Bool.and_eq_true] at hd
  exact hs.put hd.1.1.1.1 hp

theorem row {reach : StrandReach} {start : Row P} {es : List RowEvent} {ctl : Control P}
    (hs : RootsExist s) (h : execRow reach start s [] = .ok t es ctl) : RootsExist t := by
  refine execRow_induction _ _ _ _ _ _ h (fun u _ => RootsExist u) hs ?_
  intro row u acc a added next v _ ha _ hu
  cases ha with
  | read => exact hu
  | consume _ hd _ hp => exact hu.of_access hd hp
  | write _ hd hp => exact hu.of_access hd hp
  | @claim _ _ _ _ _ _ value _ _ hd _ _ hp =>
    cases value with
    | none => simp only [Option.some.injEq] at hp; subst v; exact hu
    | some _ => exact hu.of_access hd hp

theorem bind (hs : RootsExist s) (a : ActId) (args : List (String × Held)) :
    RootsExist (bindArgs s a args) := by
  suffices ∀ u : Store, RootsExist u → a ∈ u.acts →
      RootsExist (args.foldl (fun z nv => z.setRoot (.binding a nv.1) (some nv.2)) u) by
    apply this (s.beginActivation a) _ (by simp [Store.beginActivation])
    intro r v hv
    have h := hs r v hv
    cases r with
    | binding b x =>
      simp [Store.rootExists] at h
      simp [Store.rootExists, Store.beginActivation, h]
    | _ => rfl
  induction args with
  | nil => exact fun _ h _ => h
  | cons nv tail ih =>
    intro u hu ha
    exact ih _ (hu.set (fun _ _ => by simp [Store.rootExists, ha])) ha

theorem drop (hs : RootsExist s) (a : ActId) : RootsExist (s.dropActivation a) := by
  intro r v hv
  obtain ⟨hm, hne⟩ := List.mem_filter.mp hv
  have h := hs r v hm
  cases r with
  | binding b x =>
    simp [Store.rootExists] at h
    simp at hne
    simp [Store.rootExists, Store.dropActivation, h, hne]
  | _ => rfl

theorem handles {os : List ObjId} (h : endHandles m id os = .ok (m', pend)) :
    m'.store = m.store := by
  induction os generalizing m m' pend with
  | nil => simp only [endHandles, Except.ok.injEq, Prod.mk.injEq] at h; rw [← h.1]
  | cons o os ih =>
    unfold endHandles at h
    split at h
    · cases h
    · rename_i m1 p h1
      have e : m1.store = m.store := by
        simp only [endHandle] at h1
        repeat' split at h1
        all_goals first | (cases h1; done) | (cases h1; rw [Machine.emit_store]; rfl)
      split at h
      · cases h
      · rename_i m2 q h2
        cases h
        exact (ih h2).trans e

theorem put_after_removal {q : Root} (hs : RootsExist s) (he : s.rootExists p.root = true)
    (hp : (s.setRoot q none).put p w = some t) : RootsExist t := by
  apply RootsExist.put _ _ hp
  · exact hs.set (fun _ h => by cases h)
  · exact he

end RootsExist

end

section
variable {Ty : Type} [DecidableEq Ty]

/-- The object a creation makes holds the value it receives at its root, and
the handle it gives is written to its destination: the store of the machine
`create` leaves. -/
theorem create_ok_store {P : Type} {m mc : Machine P} {s : StrandId} {holding : List ObjId} {o : ObjId}
    {kind : ObjKind} {walk : Owned → List ObjId} {value : Owned} {dest : Place}
    (h : create m s holding o kind walk value dest = .ok mc) :
    (m.store.setRoot (kind.root o) (some (.owned value))).put dest (some (.owned (.handle o))) =
      some mc.store := by
  simp only [create, lifecycleWrite, Machine.emit_store] at h
  split at h
  · cases h
    simp only [Machine.emit_store]
    assumption
  · cases h

/-! ## The machine after a step that goes on at a node, and after a creation -/

section
variable {C P : Type} [Code C P]

/-- A row step of a strand of a realized run that owes no step and runs rows:
`stepBy` commits what `applyControl` makes of the machine just after the row
(`Machine.afterStampedRow`), with the step counted and pending changes carried. -/
theorem rowStep_of_stepFrom {R : SeqRun C P Ty} {m m' : Machine P} {s : StrandId} {st : Strand P}
    {f : Frame P} {callers : List (Frame P)} {store : Store} {evs : List RowEvent} {ctl : Control P}
    (hfrom : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hfr : st.frames = f :: callers) (hres : R.result m st f = .ok store evs ctl) :
    ∃ m'' e, applyControl R.env
        (m.afterStampedRow s store evs (rowStamp R.code m.store store st f callers ctl))
        (windowStrand { st with steps := st.steps + 1, frames := f :: callers } callers ctl
          (windowBoundary R.code m.store store st f callers ctl))
        f callers ctl (RowEvent.accesses evs)
        (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) =
        .next m'' e ∧ m' = commit m'' e := by
  have hid : st.id = s := strand?_id hfrom.2.2.1
  unfold SeqRun.StepFrom at hfrom
  obtain ⟨_, _, hs, hstep, _⟩ := hfrom
  obtain ⟨m'', e, hss⟩ := stepBy_next hstep
  have hm' : m' = commit m'' e := by
    unfold stepBy at hstep
    simp only [hss] at hstep
    split at hstep
    · exact (Option.some.inj hstep).symm
    · cases hstep
  obtain ⟨hend, ⟨st₀, hs₀, hcomp⟩, hexh⟩ := stepStrand_next_shape hss
  have hst₀ : st₀ = st := Option.some.inj (hs₀.symm.trans hs)
  rw [hst₀] at hcomp
  rw [stepStrand_row hend hs hcomp hexh hp hm] at hss
  unfold rowStep at hss
  have hreach : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
  rw [hreach] at hss
  unfold Realized.result at hres
  simp only [hfr, hres] at hss
  refine ⟨m'', e, ?_, hm'⟩
  rw [← hid, Machine.afterStampedRow_eq]
  exact hss

/-- A strand that runs rows and owes no step has a frame, whose row is
defined, wherever it steps. -/
theorem row_of_stepFrom {R : SeqRun C P Ty} {m m' : Machine P} {s : StrandId} {st : Strand P}
    (hfrom : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run) :
    ∃ f callers store evs ctl, st.frames = f :: callers ∧ R.result m st f = .ok store evs ctl := by
  obtain ⟨m'', e, hss⟩ := stepBy_next hfrom.2.2.2.1
  obtain ⟨hend, ⟨st', hst', hcomp⟩, hexh⟩ := stepStrand_next_shape hss
  obtain rfl := Option.some.inj (hfrom.2.2.1.symm.trans hst')
  rw [stepStrand_row hend hst' hcomp hexh hp hm] at hss
  have hreach : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
  unfold rowStep at hss
  rw [hreach] at hss
  cases hfr : st.frames with
  | nil => simp [hfr] at hss
  | cons f callers =>
    cases hex : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] with
    | stuck why => simp [hfr, hex] at hss
    | ok store evs ctl => exact ⟨f, callers, store, evs, ctl, rfl, hex⟩

/-- The machine a realized row step that goes on at `n` leaves: the machine
just after its row, its strand's running frame at `n`, committed. -/
theorem goto_machine {R : SeqRun C P Ty} {m m' : Machine P} {s : StrandId} {st : Strand P}
    {f : Frame P} {callers : List (Frame P)} {store : Store} {evs : List RowEvent} {n : P}
    (hfrom : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hfr : st.frames = f :: callers) (hres : R.result m st f = .ok store evs (.goto n)) :
    ∃ e, m' = commit ((m.afterRow s store evs).setStrand
      { st with steps := st.steps + 1, frames := { f with point := n } :: callers }) e := by
  obtain ⟨m'', e, hac, hm'⟩ := rowStep_of_stepFrom hfrom hp hm hfr hres
  simp only [applyControl] at hac
  cases hac
  exact ⟨_, hm'⟩

/-- The machine a realized row step that creates an object leaves: the
object made from the machine just after the row (`create`), the origin's
count of creations advanced, its strand's running frame at `n`, committed. -/
theorem create_machine {R : SeqRun C P Ty} {m m' : Machine P} {s : StrandId} {st : Strand P}
    {f : Frame P} {callers : List (Frame P)} {store : Store} {evs : List RowEvent}
    {k : ObjKind} {w : Owned → List ObjId} {v : Owned} {d : Place} {n : P}
    (hfrom : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hfr : st.frames = f :: callers) (hres : R.result m st f = .ok store evs (.create k w v d n)) :
    ∃ mc e, create (m.afterRow s store evs) st.id st.writes
        (f.origin, ((m.afterRow s store evs).counts f.origin).creations) k w v (st.reached d) = .ok mc ∧
      m' = commit ((mc.setCounts f.origin { (m.afterRow s store evs).counts f.origin with
          creations := ((m.afterRow s store evs).counts f.origin).creations + 1 }).setStrand
        { st with steps := st.steps + 1, frames := { f with point := n } :: callers }) e := by
  obtain ⟨m'', e, hac, hm'⟩ := rowStep_of_stepFrom hfrom hp hm hfr hres
  simp only [applyControl] at hac
  split at hac
  · rename_i mc hmc
    cases hac
    exact ⟨mc, _, hmc, hm'⟩
  · cases hac

end

/-! ## The analysis's state at a running frame -/

/-- At a running frame of a realized run, the analysis has a state on entry
to the frame's node: the step clause of `RealizesProgram` holds there, and
`stepRealizes` is false where `nodeAt?` gives nothing. -/
theorem stateAt_running {C P : Type} [Code C P] {R : SeqRun C P Ty}
    {on : Machine P → Prop} {over : Machine P → StepSource → Machine P → Prop}
    (hreal : R.RealizesOn on over)
    {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} (hrun : R.Running m s st f)
    (here : R.At m → on m := by realized_here) :
    ∃ fn j b a node, R.nodeOf f.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ R.stateAt fn j = some a ∧
      b.nodes[j]? = some node := by
  obtain ⟨fn, j, hn, hrz⟩ := realizes_at hreal hrun
  unfold stepRealizes stepRealizesAt at hrz
  cases hat : nodeAt? R.tc R.prog R.pr fn j with
  | none => rw [hat] at hrz; simp at hrz
  | some x =>
    obtain ⟨c, st0, node⟩ := x
    obtain ⟨b, hb, hs, hnd, _⟩ := nodeAt?_some hat
    exact ⟨fn, j, b, st0, node, hn, hb, Realized.stateAt_of hb hs, hnd⟩

/-! ## The running frame moving within its function -/

omit [DecidableEq Ty] in
/-- The declared types of a stack's roots do not change when its running
frame moves to another node of its function. -/
theorem stackRootTy_point {P : Type} {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty} {f : Frame P}
    {n : P} {callers : List (Frame P)} {fn j k : Nat} (hj : nodeOf f.point = some (fn, j))
    (hk : nodeOf n = some (fn, k)) :
    stackRootTy prog nodeOf ({ f with point := n } :: callers) = stackRootTy prog nodeOf (f :: callers) := by
  funext s r
  cases r with
  | binding a x =>
    unfold stackRootTy
    cases ha : f.act == a with
    | true => simp [List.find?, ha, hj, hk]
    | false => simp [List.find?, ha]
  | state o =>
    unfold stackRootTy
    simp [List.findSome?_cons, hj, hk]
  | _ => rfl

section
variable {C P : Type} [Code C P]

omit [Code C P] in
/-- A waiting frame holds what the frame above it may write alike when the
frame above moves to another node of its function: the clause reads only the
frame above's function, activation and saved destinations (`waitsHeld`). -/
theorem waitsHeldAt_point {R : SeqRun C P Ty} {m : Machine P} {g f : Frame P} {n : P} {fn j k : Nat}
    (hj : R.nodeOf f.point = some (fn, j)) (hk : R.nodeOf n = some (fn, k)) :
    R.WaitsHeldAt m g { f with point := n } ↔ R.WaitsHeldAt m g f := by
  unfold SeqRun.WaitsHeldAt
  constructor
  · rintro ⟨fg, r, fa, ja, h1, h2, h3⟩
    have h2' : R.nodeOf n = some (fa, ja) := h2
    rw [hk] at h2'
    have hfa : fn = fa := (Prod.mk.inj (Option.some.inj h2')).1
    refine ⟨fg, r, fn, j, h1, hj, ?_⟩
    rw [hfa]
    exact h3
  · rintro ⟨fg, r, fa, ja, h1, h2, h3⟩
    rw [hj] at h2
    have hfa : fn = fa := (Prod.mk.inj (Option.some.inj h2)).1
    refine ⟨fg, r, fn, k, h1, hk, ?_⟩
    rw [hfa]
    exact h3

omit [Code C P] in
/-- A waiting frame keeps the places the frame above it writes alike when
that frame moves to another node of its function: the clause reads only the
frame above's function and saved destinations (`PendingHeld`). -/
theorem pendingHeld_point {R : SeqRun C P Ty} {m : Machine P} {g f : Frame P} {rest : List (Frame P)}
    {holes : List Place} {n : P} {fn j k : Nat}
    (hj : R.nodeOf f.point = some (fn, j)) (hk : R.nodeOf n = some (fn, k)) :
    R.PendingHeld m g rest holes { f with point := n } ↔ R.PendingHeld m g rest holes f := by
  unfold SeqRun.PendingHeld
  refine and_congr Iff.rfl (and_congr ⟨fun h i d hd => ?_, fun h i d hd => ?_⟩ Iff.rfl)
  · obtain ⟨fa, ja, b, t, h1, h2, h3, h4⟩ := h i d hd
    have h1' : R.nodeOf n = some (fa, ja) := h1
    rw [hk] at h1'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1')
    exact ⟨fn, j, b, t, hj, h2, h3, h4⟩
  · obtain ⟨fa, ja, b, t, h1, h2, h3, h4⟩ := h i d hd
    rw [hj] at h1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
    exact ⟨fn, k, b, t, hk, h2, h3, h4⟩

omit [Code C P] in
/-- The frames that wait agree alike when the running frame above them moves
to another node of its function. -/
theorem suspendedAgree_point {R : SeqRun C P Ty} {m : Machine P} {frames : List (Frame P)} {f : Frame P}
    {n : P} {fn j k : Nat} (hj : R.nodeOf f.point = some (fn, j)) (hk : R.nodeOf n = some (fn, k))
    (holes : List Place) (callers : List (Frame P)) :
    R.SuspendedAgree m frames holes { f with point := n } callers ↔ R.SuspendedAgree m frames holes f callers := by
  cases callers with
  | nil => simp [SeqRun.SuspendedAgree]
  | cons g rest => simp only [SeqRun.SuspendedAgree, waitsHeldAt_point hj hk, pendingHeld_point hj hk]

/-! ## The valuations across a step -/

/-- After a step of a realized run, the frame `f'` of the strand that runs
next agrees at the machine reached under its own valuation where it agrees
there under the valuation the frame `f` of its activation had at the machine
the step starts from (`CapturesKept`). -/
theorem frameAgreesAt_of_valued {R : SeqRun C P Ty}
    {m m' : Machine P} {s t t' : StrandId} {st st' : Strand P} {f f' : Frame P} {callers rest : List (Frame P)}
    (hreal : R.Carries m (.strand s) m')
    (hreach : R.At m) (hstep : R.Goes m (.strand s) m')
    (hst : m.strand? t = some st) (hfr : st.frames = f :: callers) (hst' : m'.strand? t' = some st')
    (hfr' : st'.frames = f' :: rest) (hact : f'.act = f.act) {fn j : Nat} {b : Body Ty} {a : AState Ty}
    (hn : R.nodeOf f'.point = some (fn, j)) (hb : R.prog[fn]? = some b) (ha : R.stateAt fn j = some a)
    {frames : List (Frame P)} {holes releasing : List Place}
    (h : frameAgrees R.tc (R.val m f) m'.store m'.trace (R.rootTy frames m'.store) b f'.act holes releasing a = true) :
    R.FrameAgreesAt m' frames f' holes releasing := by
  refine ⟨fn, j, b, a, hn, hb, ha, ?_⟩
  exact frameAgrees_of_capturesKept hreal hreach hstep hst (by rw [hfr]; exact List.mem_cons_self) hst' hfr' hact
    hn hb ha h

/-- After a step of a realized run that keeps the frames waiting below the
running one, they agree at the machine reached exactly when they agree there
with every frame valued as at the machine the step starts from
(`Realized.valuedAt`): a step keeps every symbol of a frame that waits
(`CapturesKept`). -/
theorem suspendedAgree_after {R : SeqRun C P Ty}
    {m m' : Machine P} {s t t' : StrandId} {st st' : Strand P} {f f' : Frame P} {callers : List (Frame P)}
    (hreal : R.Carries m (.strand s) m')
    (hreach : R.At m) (hstep : R.Goes m (.strand s) m')
    (hst : m.strand? t = some st) (hfr : st.frames = f :: callers) (hst' : m'.strand? t' = some st')
    (hfr' : st'.frames = f' :: callers) (frames : List (Frame P)) (holes : List Place) :
    (R.valuedAt m).SuspendedAgree m' frames holes f' callers ↔ R.SuspendedAgree m' frames holes f' callers := by
  refine SeqRun.suspendedAgree_valuedAt (R := R) (m := m) (x := m') (y := m') (frames := frames) rfl rfl
    holes f' callers ?_
  intro g hg
  exact (capturesKept_step m m' s hreal t t' st st' g g hreach hstep hst
    (by rw [hfr]; exact List.mem_cons_of_mem _ hg) hst' rfl).2.2 f callers f' callers hfr hg hfr' hg

end

end

/-! ## A goto and the state it reaches -/

namespace NodeEntry

variable {P Ty : Type}

/-- A goto follows a graph edge. -/
theorem target [DecidableEq Ty] {tc : TypeCells Ty} {prog : OwnProgram Ty} {fn j : Nat} {b : Body Ty}
    {node : Node Ty} {pr : Nat → Query Ty → Bool} {nodeOf : NodeMap P Ty}
    {val : Valuation} {a : AState Ty} {store : Store} {act : ActId} {next : P}
    (hn : b.nodes[j]? = some node)
    (h : controlMatches (ctxAt tc pr b j) fn prog nodeOf val a node.evs store act (.goto next) = true) :
    ∃ k, nodeOf next = some (fn, k) ∧ (k ∈ node.succ ∨ node.back = some k) := by
  unfold controlMatches at h
  generalize nodeReleases (ctxAt tc pr b j) a node.evs = pair at h
  obtain ⟨_, _⟩ := pair
  replace h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).2
  cases hp : nodeOf next with
  | none => simp [hp] at h
  | some pair =>
    obtain ⟨g, k⟩ := pair
    have hh : g = fn ∧ (k ∈ node.succ ∨ node.back = some k) := by simpa [hp, ctxAt, hn] using h
    exact ⟨k, by simp [hh.1], hh.2⟩

/-! ## Parameters on entry -/

private theorem live_bind (s : AState Ty) (x y : String) :
    x ∈ (s.bind y).live ↔ x ∈ s.live ∨ x = y := by
  simp only [AState.bind]
  split
  · rename_i h
    have hm : y ∈ s.live := by simpa using h
    exact ⟨Or.inl, fun h => h.elim id (fun he => he.symm ▸ hm)⟩
  · simp

/-- The bindings live at a body's entry are its value parameters. -/
theorem entry_live (b : Body Ty) (x : String) :
    x ∈ (entryState b).live ↔ ∃ t, (x, t, BindMode.own) ∈ b.params := by
  suffices x ∈ (entryState b).live ↔
      x ∈ ({} : AState Ty).live ∨ ∃ t, (x, t, BindMode.own) ∈ b.params by simpa using this
  unfold entryState
  generalize b.params = ps
  generalize ({} : AState Ty) = s
  induction ps generalizing s with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨y, t, mode⟩ := p
    rw [List.foldl_cons, ih]
    cases mode with
    | ref => simp [AState.bindRef]
    | own =>
      simp only [live_bind, List.mem_cons]
      constructor
      · rintro ((h | rfl) | ⟨u, h⟩)
        · exact .inl h
        · exact .inr ⟨t, .inl rfl⟩
        · exact .inr ⟨u, .inr h⟩
      · rintro (h | ⟨u, he | h⟩)
        · exact .inl (.inl h)
        · exact .inl (.inr (Prod.mk.inj he).1)
        · exact .inr ⟨u, h⟩

theorem entry_holder (b : Body Ty) :
    ∀ h ∈ (entryState b).holders, ∃ t, (h.name, t, BindMode.ref) ∈ b.params ∧
      h.targets = [.path ⟨.refParam h.name, []⟩] := by
  unfold entryState
  apply Joins.fold_inv (fun s : AState Ty => ∀ h ∈ s.holders,
    ∃ t, (h.name, t, BindMode.ref) ∈ b.params ∧ h.targets = [.path ⟨.refParam h.name, []⟩])
  · simp
  rintro s ih ⟨x, t, mode⟩ hp h hh
  cases mode with
  | own => exact ih h hh
  | ref =>
    rcases List.mem_append.mp hh with hm | hm
    · exact ih h (List.mem_filter.mp hm).1
    · rw [List.mem_singleton.mp hm]
      exact ⟨t, hp, rfl⟩

/-- A parameter's name is declared as the parameter. -/
theorem lookup_param (ps locals : List (String × Ty × BindMode))
    (hd : (ps.map Prod.fst).Nodup) {x : String} {t : Ty} {mode : BindMode}
    (hp : (x, t, mode) ∈ ps) :
    (ps ++ locals).find? (·.1 == x) = some (x, t, mode) ∧
      ∃ i, ps.findIdx? (·.1 == x) = some i ∧ ps[i]? = some (x, t, mode) := by
  induction ps with
  | nil => cases hp
  | cons p ps ih =>
    obtain ⟨y, u, m⟩ := p
    rw [List.map_cons, List.nodup_cons] at hd
    obtain ⟨hn, hd⟩ := hd
    rcases List.mem_cons.mp hp with he | hm
    · cases he
      exact ⟨by simp, 0, by simp [List.findIdx?_cons], rfl⟩
    · have ne : y ≠ x := fun eq => hn (List.mem_map.mpr ⟨_, hm, eq.symm⟩)
      obtain ⟨hf, i, hi, hg⟩ := ih hd hm
      exact ⟨by simp [ne, hf], i + 1, by simp [List.findIdx?_cons, ne, hi],
        by simpa using hg⟩

end NodeEntry

end Kernel
