import Whitefoot.OwnProofs.ExitFacts
import Whitefoot.OwnProofs.Store
import Whitefoot.OwnProofs.NodeAcceptance
import Whitefoot.OwnProofs.RowSteps
import Whitefoot.OwnProofs.Joins
import Whitefoot.OwnProofs.Consequences
import Whitefoot.RelProofs
import Std.Data.String.ToNat

/-!
# Part L4, block D, part 3: steps within a function and data shared with creation

Lemmas both block D's proof of `GotoStepAgrees` and its proof of
`CreateStepAgrees` read: the machine a realized row step leaves, in terms of
the machine just after its row (`Machine.afterRow`), after a step that goes
on at a node (`goto_machine`) and after a creation (`create_machine`,
`create_ok_store`), with its store, trace, record and, in a run of a
sequential program, its one strand (`strands_after`, `goto_after`,
`create_after`); that no strand of such a run redirects a place, so a
creation's handle lands on the binding its node names (`reached_noRedirect`,
`Strand.reached_nil`); the analysis's state at a
running frame's node (`stateAt_running`); that the declared types of a
stack's roots, a waiting frame's hold on what the frame above writes and the
waiting frames' agreement do not change when the running frame moves within
its function (`stackRootTy_point`, `waitsHeldAt_point`,
`suspendedAgree_point`); and the valuations of the running and the waiting
frames across the step (`frameAgreesAt_of_valued`, `suspendedAgree_after`).

The proof of `gotoStepAgrees_of_obligations` combines row, edge and
suspended-frame agreement. A self transfer instead binds the parameters
anew at node zero. The row's accesses and binding records establish the
entry invariant from the captured arguments. The same induction that
rules out redirection proves that each populated root exists, so that
reading a value at a reference target also establishes its existence.
-/

namespace Kernel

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

/-- Replacing the one strand of a machine by a strand of its identity leaves
that strand alone. -/
theorem setStrand_one {m : Machine P} {x y : Strand P} (h : m.strands = [x]) (hid : y.id = x.id) :
    (m.setStrand y).strands = [y] := by
  simp [Machine.setStrand, h, hid]

/-- The strand a machine finds by an identity has that identity. -/
theorem strand?_id {m : Machine P} {s : StrandId} {st : Strand P} (h : m.strand? s = some st) : st.id = s := by
  have h₁ : m.strands.find? (·.id == s) = some st := h
  have h₂ := List.find?_some h₁
  simpa using h₂

/-- A machine whose one strand is `y` finds `y` by its identity, and finds no
other strand. -/
theorem strand?_one {m : Machine P} {y : Strand P} (h : m.strands = [y]) :
    m.strand? y.id = some y ∧ ∀ t x, m.strand? t = some x → x = y := by
  refine ⟨by simp [Machine.strand?, h], ?_⟩
  intro t x hx
  have hmem := List.mem_of_find?_eq_some hx
  rw [h, List.mem_singleton] at hmem
  exact hmem

/-! ## No strand of a realized run redirects a place -/

/-- Every strand of a machine redirects no place: only an overlap site's
members redirect the cells they accumulate. -/
def NoRedirect (m : Machine P) : Prop := ∀ x ∈ m.strands, x.redirect = []

theorem NoRedirect.of_strands {m m' : Machine P} (h : m'.strands = m.strands) (hm : NoRedirect m) :
    NoRedirect m' :=
  fun x hx => hm x (h ▸ hx)

theorem NoRedirect.setStrand {m : Machine P} {y : Strand P} (h : NoRedirect m) (hy : y.redirect = []) :
    NoRedirect (m.setStrand y) := by
  intro z hz
  simp only [Machine.setStrand, List.mem_map] at hz
  obtain ⟨a, ha, rfl⟩ := hz
  split
  · exact hy
  · exact h a ha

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

/-- A step a strand owes keeps every strand from redirecting. -/
theorem noRedirect_pendingStep {m m'' : Machine P} {st : Strand P} {p : Pending} {e : List Effect}
    (h : pendingStep m st p = .next m'' e) (hm : NoRedirect m) (hst : st.redirect = []) : NoRedirect m'' := by
  cases p with
  | release q walk =>
    cases hr : release walk m st.id q with
    | error err => simp [pendingStep, hr] at h
    | ok res =>
      obtain ⟨m2, pend⟩ := res
      simp only [pendingStep, hr] at h
      cases h
      exact NoRedirect.setStrand (NoRedirect.of_strands (release_strands hr) hm) hst
  | endOfLife o recv =>
    cases hr : endOfLife m st.id o recv with
    | error err => simp [pendingStep, hr] at h
    | ok res =>
      obtain ⟨m2, pend⟩ := res
      simp only [pendingStep, hr] at h
      cases h
      exact NoRedirect.setStrand (NoRedirect.of_strands (endOfLife_strands hr) hm) hst
  | drop act =>
    simp only [pendingStep] at h
    split at h
    · cases h
    · cases h
      exact NoRedirect.setStrand (NoRedirect.of_strands
        (by simp only [Machine.dropActivation_strands, Machine.emit_strands]) hm) hst

/-- A control that goes on at points of nodes keeps every strand from
redirecting: it replaces the running strand by one of its own redirection,
or ends the execution. -/
theorem noRedirect_applyControl {nodeOf : P → Option (Nat × Nat)} {env : Env} {m m'' : Machine P}
    {st : Strand P} {f : Frame P} {callers : List (Frame P)} {ctl : Control P} {accs : List Access}
    {eff e : List Effect} (h : applyControl env m st f callers ctl accs eff = .next m'' e)
    (hm : NoRedirect m) (hst : st.redirect = []) (hgo : ControlGoesOn nodeOf ctl) : NoRedirect m'' := by
  have hset : ∀ (m0 : Machine P) (y : Strand P), m0.strands = m.strands → y.redirect = [] →
      NoRedirect (m0.setStrand y) :=
    fun m0 y h0 hy => NoRedirect.setStrand (NoRedirect.of_strands h0 hm) hy
  have hsame : ∀ m0 : Machine P, m0.strands = m.strands → NoRedirect m0 :=
    fun m0 h0 => NoRedirect.of_strands h0 hm
  cases ctl
  case goto n =>
    simp only [applyControl] at h
    cases h
    exact hset _ _ rfl hst
  case call entry args dest resume =>
    simp only [applyControl] at h
    cases h
    exact hset _ _ (by simp [Machine.setCounts, Machine.emit_strands]) hst
  case ret r =>
    cases callers with
    | nil =>
      simp only [applyControl] at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h; exact hsame _ (by simp [Machine.emit_strands]))
        | (rename_i hw; have same := lifecycleWrite_strands hw; cases h; exact hset _ _ same hst)
        | (cases h; exact hset _ _ rfl hst)
        | (cases h; exact hset _ _ (Machine.lastReturn_strands _ _ _) hst)
    | cons g rest =>
      simp only [applyControl] at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h; refine hset _ _ ?_ hst; rw [writePairs_strands (by assumption)]
           simp only [Machine.dropActivation_strands, Machine.emit_strands])
        | (cases h; refine hset _ _ ?_ hst; (try simp [Machine.emit_strands]); done)
        | (cases h; refine hsame _ ?_; (try simp [Machine.emit_strands]); done)
  case scopeExit es rs n =>
    simp only [applyControl] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; exact hset _ _ (by first | simp [Machine.emit_strands] | (split <;> simp [Machine.emit_strands]))
          hst)
  case create k w v d n =>
    cases k
    case shared =>
      simp only [applyControl] at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h; exact hset _ _ (by simp only [Machine.setCounts]; rw [create_strands (by assumption)]) hst)
    all_goals exact False.elim hgo
  all_goals exact False.elim hgo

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

theorem lifecycle {holding : List ObjId} {v : Held}
    (hs : RootsExist m.store) (h : lifecycleWrite m id holding p v = .ok m') : RootsExist m'.store := by
  simp only [lifecycleWrite] at h
  split at h
  · rename_i t hd hp
    cases h
    rw [Machine.emit_store]
    exact hs.of_access hd hp
  · cases h

/-- Each returned value is installed by the usual checked write. -/
theorem writes {holding : List ObjId} {pairs : List (Place × Held)}
    (hs : RootsExist m.store) (h : writePairs m id holding pairs = .ok m') :
    RootsExist m'.store := by
  induction pairs generalizing m with
  | nil =>
    simp only [writePairs] at h
    cases h
    exact hs
  | cons pair rest ih =>
    obtain ⟨p, v⟩ := pair
    simp only [writePairs] at h
    split at h
    · rename_i hw
      exact ih (hs.lifecycle hw) h
    · cases h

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

theorem released {walk : Owned → List ObjId} (hs : RootsExist m.store)
    (h : release walk m id p = .ok (m', pend)) : RootsExist m'.store := by
  unfold release at h
  split at h
  · rename_i v t hg hp
    have hr : m.store.rootExists p.root = true := by
      cases he : m.store.root? p.root with
      | some x => exact hs _ _ (ov_root?_mem he)
      | none => cases hpath : p.path <;> simp [Store.get?, hpath, he] at hg
    have ht := hs.put hr hp
    repeat' split at h
    all_goals first
      | (rw [handles h]; simp only [Machine.emit_store]; exact ht)
      | (cases h; rw [Machine.emit_store]; exact ht)
  · cases h

theorem put_after_removal {q : Root} (hs : RootsExist s) (he : s.rootExists p.root = true)
    (hp : (s.setRoot q none).put p w = some t) : RootsExist t := by
  apply RootsExist.put _ _ hp
  · exact hs.set (fun _ h => by cases h)
  · exact he

theorem life {o : ObjId} {recv : Option Place} (hs : RootsExist m.store)
    (h : endOfLife m id o recv = .ok (m', pend)) : RootsExist m'.store := by
  simp only [endOfLife, Machine.emit_store, Machine.setObj] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · split at h
        · cases h; rw [Machine.emit_store]; exact hs
        · cases h
      · split at h
        · cases h
        · rename_i hex
          simp [Store.placeExists] at hex
          split at h
          · cases h
          · split at h
            · cases h
            · rename_i hp
              cases h
              rw [Machine.emit_store]
              apply hs.put_after_removal _ hp
              exact hex.1.1

theorem pending {st : Strand P} {owed : Pending} {e : List Effect}
    (hs : RootsExist m.store) (h : pendingStep m st owed = .next m' e) : RootsExist m'.store := by
  cases owed <;> simp only [pendingStep] at h <;> split at h
  all_goals first
    | (cases h; done)
    | (rename_i he; cases h; simp only [Machine.setStrand]; exact hs.released he)
    | (rename_i he; cases h; simp only [Machine.setStrand]; exact hs.life he)
    | (cases h; simp only [Machine.setStrand, Machine.dropActivation_store, Machine.emit_store]
       exact hs.drop _)

theorem control {nodeOf : P → Option (Nat × Nat)} {env : Env} {st : Strand P}
    {f : Frame P} {callers : List (Frame P)} {ctl : Control P} {accs : List Access}
    {eff e : List Effect} (hs : RootsExist m.store) (hgo : ControlGoesOn nodeOf ctl)
    (h : applyControl env m st f callers ctl accs eff = .next m' e) : RootsExist m'.store := by
  cases ctl
  case goto => simp only [applyControl] at h; cases h; exact hs
  case call =>
    simp only [applyControl] at h
    cases h
    simp only [Machine.setStrand, Machine.setCounts, Machine.emit_store]
    exact hs.bind _ _
  case ret =>
    simp only [applyControl] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; exact hs)
      | (cases h; simp only [Machine.setStrand, Machine.emit_store]; exact hs)
      | (cases h; simp only [Machine.setStrand]; exact hs.drop _)
      | (cases h
         simp only [Machine.setStrand, Machine.lastReturn_store]
         split
         · exact hs
         · exact hs.drop _)
      | (rename_i hw; have roots := RootsExist.lifecycle hs hw; cases h
         simpa only [Machine.setStrand] using roots)
      | (rename_i hw; cases h; apply RootsExist.writes _ hw
         simp only [Machine.dropActivation_store, Machine.emit_store]; exact hs.drop _)
  case scopeExit =>
    simp only [applyControl] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; simp only [Machine.setStrand, Machine.emit_store]; exact hs)
  case create k _ _ _ _ =>
    cases k
    case shared =>
      simp only [applyControl] at h
      split at h
      · rename_i hc
        cases h
        simp only [create] at hc
        apply RootsExist.lifecycle _ hc
        rw [Machine.emit_store]
        exact hs.set (fun _ _ => rfl)
      · cases h
    all_goals exact False.elim hgo
  all_goals exact False.elim hgo

end RootsExist

end

section
variable {Ty : Type} [DecidableEq Ty]

/-- No strand of a machine a realized run of a program that starts and joins
no strand reaches redirects a place: the run starts with one strand that
redirects nothing, a step it owes keeps that, and a realized row step of such
a program ends with a control that goes on at points of nodes
(`controlMatches_goesOn`), which starts no member of an overlap site.
The single running strand cannot receive a host production. Host
termination preserves both the strands and the store, so it also keeps
the invariant that each populated binding has a live activation. -/
theorem reached_noRedirect_roots {C P : Type} [Code C P] {c : C} {env : Env} {tc : TypeCells Ty}
    {pr : Nat → Nat → Query Ty → Bool} {prog : OwnProgram Ty} {nodeOf : P → Option (Nat × Nat)}
    {val : Machine P → Frame P → Valuation} (hseq : prog.sequential = true)
    (hreal : RealizesProgram c env tc pr prog nodeOf val)
    {m : Machine P} (hr : Reaches c env (Machine.start c) m) : NoRedirect m ∧ RootsExist m.store := by
  refine reaches_invariant (fun u => NoRedirect u ∧ RootsExist u.store) ?_ ?_ hr
  · refine ⟨?_, by
      unfold RootsExist
      intro r h hm
      obtain ⟨_, _, _, rfl, _⟩ := Machine.start_root_mem hm
      rfl⟩
    intro x hx
    simp only [Machine.start, List.mem_singleton] at hx
    subst hx
    rfl
  · rintro m m' src hrm ⟨hnr, roots⟩ hstep
    cases src with
    | host s =>
      obtain ⟨x, hsts, hxm, _⟩ := reached_shape hseq hreal hrm
      exact (RunShape.no_production hsts hxm hstep).elim
    | terminate =>
      obtain ⟨_, _, _, hs, _, _, store, _⟩ := stepAt_terminate hstep
      exact ⟨NoRedirect.of_strands hs hnr, store.symm ▸ roots⟩
    | strand s =>
      have hstep : stepBy c env m s = some m' := hstep
      obtain ⟨m'', e, hss⟩ := stepBy_next hstep
      have hm' : m' = commit m'' e := by
        unfold stepBy at hstep
        simp only [hss] at hstep
        split at hstep
        · exact (Option.some.inj hstep).symm
        · cases hstep
      subst hm'
      change NoRedirect m'' ∧ RootsExist m''.store
      obtain ⟨hend, ⟨st, hs, hcomp⟩, hexh⟩ := stepStrand_next_shape hss
      have hst : st.redirect = [] := hnr st (List.mem_of_find?_eq_some hs)
      cases hp : st.pending with
      | cons p rest =>
        rw [stepStrand_pending hend hs hcomp hexh hp] at hss
        exact ⟨noRedirect_pendingStep hss hnr hst, roots.pending hss⟩
      | nil =>
        obtain ⟨x, hsts, hxm, _⟩ := reached_shape hseq hreal hrm
        have hstx := RunShape.strand_eq hsts hs
        subst hstx
        rw [stepStrand_row hend hs hcomp hexh hp hxm] at hss
        have hreach : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
        unfold rowStep at hss
        rw [hreach] at hss
        cases hfr : st.frames with
        | nil => simp [hfr] at hss
        | cons f callers =>
          have hrun : RunningFrame c env m s st f := ⟨hrm, hend, hs, hp, hxm, callers, hfr⟩
          obtain ⟨fn, j, _, hrz⟩ := realizes_at hreal hrun
          cases hex : execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
          | stuck why => simp [hfr, hex] at hss
          | ok store evs ctl =>
            rw [hex] at hrz
            obtain ⟨cx, s0, node, _, hacts, _⟩ := stepRealizes_ok hrz
            unfold stepActs at hacts
            simp only [Bool.and_eq_true] at hacts
            have hgo := controlMatches_goesOn (stepRealizes_realizable hseq hrz) hacts.2
            simp only [hfr, hex] at hss
            refine ⟨noRedirect_applyControl hss ?_ hst hgo, RootsExist.control ?_ hgo hss⟩
            · exact NoRedirect.of_strands (by simp only [Machine.noteClaims_strands, Machine.emit_strands]) hnr
            · simp only [Machine.noteClaims_store, Machine.emit_store]
              exact roots.row hex

theorem reached_noRedirect {C P : Type} [Code C P] {c : C} {env : Env} {tc : TypeCells Ty}
    {pr : Nat → Nat → Query Ty → Bool} {prog : OwnProgram Ty} {nodeOf : P → Option (Nat × Nat)}
    {val : Machine P → Frame P → Valuation} (hseq : prog.sequential = true)
    (hreal : RealizesProgram c env tc pr prog nodeOf val)
    {m : Machine P} (hr : Reaches c env (Machine.start c) m) : NoRedirect m :=
  (reached_noRedirect_roots hseq hreal hr).1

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

/-- A creation keeps whether the machine records its events. -/
theorem create_ok_record {P : Type} {m mc : Machine P} {s : StrandId} {holding : List ObjId} {o : ObjId}
    {kind : ObjKind} {walk : Owned → List ObjId} {value : Owned} {dest : Place}
    (h : create m s holding o kind walk value dest = .ok mc) : mc.record = m.record := by
  simp only [create, lifecycleWrite] at h
  split at h
  · cases h
    simp only [Machine.emit_record]
  · cases h

/-! ## The machine after a step that goes on at a node, and after a creation -/

section
variable {C P : Type} [Code C P]

/-- The strand a step of a realized run of a sequential program starts from is the machine's one strand, of the step's identity. -/
theorem stepFrom_strands {R : Realized C P Ty} {m m' : Machine P} {s : StrandId} {st : Strand P}
    (hseq : R.prog.sequential = true)
    (hfrom : R.StepFrom m s st m') : m.strands = [st] ∧ st.id = s := by
  unfold Realized.StepFrom Realized.Reached at hfrom
  obtain ⟨⟨hreal, _, hreach, _⟩, _, hs, _⟩ := hfrom
  obtain ⟨x, hsts, _, _⟩ := reached_shape hseq hreal hreach
  refine ⟨?_, strand?_id hs⟩
  rw [hsts, RunShape.strand_eq hsts hs]

/-- The machine a step of a realized run of a program that starts and joins
no strand reaches is one the run reaches, and every strand of it redirects no
place. -/
theorem stepFrom_reaches {R : Realized C P Ty} {m m' : Machine P} {s : StrandId} {st : Strand P}
    (hseq : R.prog.sequential = true)
    (hfrom : R.StepFrom m s st m') : Reaches R.code R.env (Machine.start R.code) m' ∧ NoRedirect m := by
  unfold Realized.StepFrom Realized.Reached at hfrom
  obtain ⟨⟨hreal, _, hreach, _⟩, _, _, hstep, _⟩ := hfrom
  exact ⟨hreach.tail (s := .strand s) hstep, reached_noRedirect hseq hreal hreach⟩

/-- A row step of a strand of a realized run that owes no step and runs rows:
`stepBy` commits what `applyControl` makes of the machine just after the row
(`Machine.afterRow`), the strand's step counted. -/
theorem rowStep_of_stepFrom {R : Realized C P Ty} {m m' : Machine P} {s : StrandId} {st : Strand P}
    {f : Frame P} {callers : List (Frame P)} {store : Store} {evs : List RowEvent} {ctl : Control P}
    (hfrom : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hfr : st.frames = f :: callers) (hres : R.result m st f = .ok store evs ctl) :
    ∃ m'' e, applyControl R.env (m.afterRow s store evs) { st with steps := st.steps + 1, frames := f :: callers }
        f callers ctl (RowEvent.accesses evs)
        (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) =
        .next m'' e ∧ m' = commit m'' e := by
  have hid : st.id = s := strand?_id hfrom.2.2.1
  unfold Realized.StepFrom at hfrom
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
  rw [← hid]
  exact hss

/-- The machine a realized row step that goes on at `n` leaves: the machine
just after its row, its strand's running frame at `n`, committed. -/
theorem goto_machine {R : Realized C P Ty} {m m' : Machine P} {s : StrandId} {st : Strand P}
    {f : Frame P} {callers : List (Frame P)} {store : Store} {evs : List RowEvent} {n : P}
    (hfrom : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hfr : st.frames = f :: callers) (hres : R.result m st f = .ok store evs (.goto n)) :
    ∃ e, m' = commit ((m.afterRow s store evs).setStrand
      { st with steps := st.steps + 1, frames := { f with point := n } :: callers }) e := by
  obtain ⟨m'', e, hac, hm'⟩ := rowStep_of_stepFrom hfrom hp hm hfr hres
  simp only [applyControl] at hac
  cases hac
  exact ⟨_, hm'⟩

/-- The machine a realized row step that creates a shared object leaves: the
object made from the machine just after the row (`create`), the origin's
count of creations advanced, its strand's running frame at `n`, committed. -/
theorem create_machine {R : Realized C P Ty} {m m' : Machine P} {s : StrandId} {st : Strand P}
    {f : Frame P} {callers : List (Frame P)} {store : Store} {evs : List RowEvent}
    {w : Owned → List ObjId} {v : Owned} {d : Place} {n : P}
    (hfrom : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hfr : st.frames = f :: callers) (hres : R.result m st f = .ok store evs (.create .shared w v d n)) :
    ∃ mc e, create (m.afterRow s store evs) st.id st.writes
        (f.origin, ((m.afterRow s store evs).counts f.origin).creations) .shared w v (st.reached d) = .ok mc ∧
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

/-- A machine a step of a realized run leaves by replacing the strand of a
machine of the run's strands with a strand `z` of its identity has the one
strand `z`, found by the step's identity and no other, and is one the run
reaches. -/
theorem strands_after {R : Realized C P Ty} {m m' M : Machine P} {s : StrandId} {st z : Strand P}
    {e : List Effect} (hseq : R.prog.sequential = true) (hfrom : R.StepFrom m s st m')
    (hm' : m' = commit (M.setStrand z) e)
    (hM : M.strands = m.strands) (hid : z.id = st.id) :
    m'.strands = [z] ∧ m'.strand? s = some z ∧ (∀ t x, m'.strand? t = some x → x = z) := by
  obtain ⟨hsts, hs⟩ := stepFrom_strands hseq hfrom
  have h : m'.strands = [z] := by
    subst hm'
    show (M.setStrand z).strands = [z]
    exact setStrand_one (x := st) (hM.trans hsts) hid
  obtain ⟨h₁, h₂⟩ := strand?_one h
  refine ⟨h, ?_, h₂⟩
  rw [← hs, ← hid]
  exact h₁

/-- The store, the trace and the record of the machine a realized row step
that goes on at `n` leaves are those of the machine just after its row, and
it has the one strand of the step, its running frame at `n`. -/
theorem goto_after {R : Realized C P Ty} {m m' : Machine P} {s : StrandId} {st : Strand P}
    {f : Frame P} {callers : List (Frame P)} {store : Store} {evs : List RowEvent} {n : P}
    (hseq : R.prog.sequential = true) (hfrom : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hfr : st.frames = f :: callers) (hres : R.result m st f = .ok store evs (.goto n)) :
    m'.store = store ∧ m'.trace = (m.afterRow s store evs).trace ∧ m'.record = m.record ∧
      m'.strand? s = some { st with steps := st.steps + 1, frames := { f with point := n } :: callers } ∧
      (∀ t x, m'.strand? t = some x →
        x = { st with steps := st.steps + 1, frames := { f with point := n } :: callers }) := by
  obtain ⟨e, he⟩ := goto_machine hfrom hp hm hfr hres
  obtain ⟨_, h₁, h₂⟩ := strands_after hseq hfrom he (Machine.afterRow_strands m s store evs) rfl
  subst he
  exact ⟨Machine.afterRow_store m s store evs, rfl, Machine.afterRow_record m s store evs, h₁, h₂⟩

/-- The machine a realized row step that creates a shared object leaves:
its store is the row's with the object's state root set to the value the
creation receives and the handle written to the binding its node names, the
destination not redirected; its record is the machine's; and it has the one
strand of the step, its running frame at `n`. The object is the origin's next
creation. -/
theorem create_after {R : Realized C P Ty} {m m' : Machine P} {s : StrandId} {st : Strand P}
    {f : Frame P} {callers : List (Frame P)} {store : Store} {evs : List RowEvent}
    {w : Owned → List ObjId} {v : Owned} {d : Place} {n : P}
    (hseq : R.prog.sequential = true) (hfrom : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hfr : st.frames = f :: callers) (hres : R.result m st f = .ok store evs (.create .shared w v d n)) :
    (store.setRoot (.state (f.origin, (m.counts f.origin).creations)) (some (.owned v))).put d
        (some (.owned (.handle (f.origin, (m.counts f.origin).creations)))) = some m'.store ∧
      m'.record = m.record ∧
      m'.strand? s = some { st with steps := st.steps + 1, frames := { f with point := n } :: callers } ∧
      (∀ t x, m'.strand? t = some x →
        x = { st with steps := st.steps + 1, frames := { f with point := n } :: callers }) := by
  obtain ⟨mc, e, hmc, he⟩ := create_machine hfrom hp hm hfr hres
  have hst : st.redirect = [] :=
    (stepFrom_reaches hseq hfrom).2 st (by rw [(stepFrom_strands hseq hfrom).1]; simp)
  have hM : ((mc.setCounts f.origin { (m.afterRow s store evs).counts f.origin with
      creations := ((m.afterRow s store evs).counts f.origin).creations + 1 }).strands) = m.strands := by
    show mc.strands = m.strands
    rw [create_strands hmc, Machine.afterRow_strands]
  obtain ⟨_, h₁, h₂⟩ := strands_after hseq hfrom he hM rfl
  have hstore := create_ok_store hmc
  rw [Machine.afterRow_store, Strand.reached_nil hst, Machine.afterRow_counts] at hstore
  have hrec := (create_ok_record hmc).trans (Machine.afterRow_record m s store evs)
  subst he
  exact ⟨hstore, hrec, h₁, h₂⟩

end

/-! ## The analysis's state at a running frame -/

/-- At a running frame of a realized run, the analysis has a state on entry
to the frame's node: the step clause of `RealizesProgram` holds there, and
`stepRealizes` is false where `nodeAt?` gives nothing. -/
theorem stateAt_running {C P : Type} [Code C P] {R : Realized C P Ty}
    (hreal : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} (hrun : RunningFrame R.code R.env m s st f) :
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
theorem stackRootTy_point {P : Type} {prog : OwnProgram Ty} {nodeOf : P → Option (Nat × Nat)} {f : Frame P}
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
theorem waitsHeldAt_point {R : Realized C P Ty} {m : Machine P} {g f : Frame P} {n : P} {fn j k : Nat}
    (hj : R.nodeOf f.point = some (fn, j)) (hk : R.nodeOf n = some (fn, k)) :
    R.WaitsHeldAt m g { f with point := n } ↔ R.WaitsHeldAt m g f := by
  unfold Realized.WaitsHeldAt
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
theorem pendingHeld_point {R : Realized C P Ty} {m : Machine P} {g f : Frame P} {rest : List (Frame P)}
    {holes : List Place} {n : P} {fn j k : Nat}
    (hj : R.nodeOf f.point = some (fn, j)) (hk : R.nodeOf n = some (fn, k)) :
    R.PendingHeld m g rest holes { f with point := n } ↔ R.PendingHeld m g rest holes f := by
  unfold Realized.PendingHeld
  refine and_congr Iff.rfl ⟨fun h d hd => ?_, fun h d hd => ?_⟩
  · obtain ⟨fa, ja, b, t, h1, h2, h3, h4⟩ := h d hd
    have h1' : R.nodeOf n = some (fa, ja) := h1
    rw [hk] at h1'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1')
    exact ⟨fn, j, b, t, hj, h2, h3, h4⟩
  · obtain ⟨fa, ja, b, t, h1, h2, h3, h4⟩ := h d hd
    rw [hj] at h1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
    exact ⟨fn, k, b, t, hk, h2, h3, h4⟩

omit [Code C P] in
/-- The frames that wait agree alike when the running frame above them moves
to another node of its function. -/
theorem suspendedAgree_point {R : Realized C P Ty} {m : Machine P} {frames : List (Frame P)} {f : Frame P}
    {n : P} {fn j k : Nat} (hj : R.nodeOf f.point = some (fn, j)) (hk : R.nodeOf n = some (fn, k))
    (holes : List Place) (callers : List (Frame P)) :
    R.SuspendedAgree m frames holes { f with point := n } callers ↔ R.SuspendedAgree m frames holes f callers := by
  cases callers with
  | nil => simp [Realized.SuspendedAgree]
  | cons g rest => simp only [Realized.SuspendedAgree, waitsHeldAt_point hj hk, pendingHeld_point hj hk]

/-! ## The valuations across a step -/

/-- After a step of a realized run, the frame `f'` of the strand that runs
next agrees at the machine reached under its own valuation where it agrees
there under the valuation the frame `f` of its activation had at the machine
the step starts from (`CapturesKept`). -/
theorem frameAgreesAt_of_valued {R : Realized C P Ty}
    (hreal : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    {m m' : Machine P} {s t t' : StrandId} {st st' : Strand P} {f f' : Frame P} {callers rest : List (Frame P)}
    (hreach : Reaches R.code R.env (Machine.start R.code) m) (hstep : stepBy R.code R.env m s = some m')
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
theorem suspendedAgree_after {R : Realized C P Ty}
    (hreal : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    {m m' : Machine P} {s t t' : StrandId} {st st' : Strand P} {f f' : Frame P} {callers : List (Frame P)}
    (hreach : Reaches R.code R.env (Machine.start R.code) m) (hstep : stepBy R.code R.env m s = some m')
    (hst : m.strand? t = some st) (hfr : st.frames = f :: callers) (hst' : m'.strand? t' = some st')
    (hfr' : st'.frames = f' :: callers) (frames : List (Frame P)) (holes : List Place) :
    (R.valuedAt m).SuspendedAgree m' frames holes f' callers ↔ R.SuspendedAgree m' frames holes f' callers := by
  refine Realized.suspendedAgree_valuedAt (R := R) (m := m) (x := m') (y := m') (frames := frames) rfl rfl
    holes f' callers ?_
  intro g hg
  exact (capturesKept_of_realizes hreal m m' s t t' st st' g g hreach hstep hst
    (by rw [hfr]; exact List.mem_cons_of_mem _ hg) hst' rfl).2.2 f callers f' callers hfr hg hfr' hg

end

end

/-! ## A goto and the state it reaches -/

namespace SelfTransfer

/-- Facts supplied by the transfer row itself. Its binding events and their
indices can be recovered without agreement of the frame on entry. -/
structure TransferRow (P Ty : Type) [DecidableEq Ty] where
  c : Ctx Ty
  fn : Nat
  a : AState Ty
  val : Valuation
  m : Machine P
  s : StrandId
  act : ActId
  store : Store
  stores : Nat → Option Store
  es : List RowEvent
  reach : StrandReach
  row : Row P
  next : P
  record : m.record = true
  distinct : c.body.boundNames.Nodup
  names : ∀ x t mode, (x, t, mode) ∈ c.body.params → machineName x = false
  run : execRow reach row m.store [] = .ok store es (.goto next)
  matchesRow : accessesMatch c.tc val m.store stores act [] (RowEvent.accesses es)
    (evAccesses c a 0 (.transfer fn c.body.params.length)) = true
  binds : ∀ x t, (x, t, .ref) ∈ c.body.params → ∀ u v, RowEvent.access u v ∈ es →
    u.place = Place.binding act x → u.claim = false
  entry : entryHeld c store act [.transfer fn c.body.params.length] = true
  passed : transferLeaves c m.store store act [.transfer fn c.body.params.length] = true

/-- Agreement at the source and the typing facts used when proving agreement
at the next entry, in addition to the row's own facts. -/
structure Handoff (P Ty : Type) [DecidableEq Ty] extends TransferRow P Ty where
  rt : Root → Option Ty
  roots : RootsExist store
  cells : LawfulCells c.tc
  rows : ∀ e ∈ c.body.row, ∃ t, (e.path.param, t, .ref) ∈ c.body.params
  oldLive : ∀ x ∈ a.live, ∀ t, c.body.decl? x = some (t, .own) → c.tc.primitive t = true
  before : frameAgrees c.tc val m.store m.trace rt c.body act [] [] a = true
  fit : fitsIn c.tc store c.body act [] a = true

variable {P Ty : Type}

/-- The transfer event is alone in its node. Its callee and arity are
fixed by the typed call, even when its body has no parameters. -/
theorem singleton [DecidableEq Ty] {tc : TypeCells Ty} {prog : OwnProgram Ty} {fn : Nat} {b : Body Ty}
    {j : Nat} {node : Node Ty} {c : Ctx Ty} {a : AState Ty}
    (ht : callsTyped tc prog = true) (hb : prog[fn]? = some b) (hn : b.nodes[j]? = some node)
    (hf : nodeFormed c a node.evs = true) (htn : node.transfers = true) :
    node.evs = [.transfer fn b.params.length] := by
  unfold Node.transfers at htn
  obtain ⟨ev, hm, hi⟩ := List.any_eq_true.mp htn
  have alone : node.evs.any Ev.standsAlone = true :=
    List.any_eq_true.mpr ⟨ev, hm, by cases ev <;> first | rfl | cases hi⟩
  simp only [nodeFormed, Bool.and_eq_true, alone, Bool.not_true, Bool.false_or, beq_iff_eq] at hf
  have hty := (callsTyped_at ht hb (List.mem_of_getElem? hn) hm).1
  cases ev <;> try cases hi
  case transfer f n =>
    simp only [evTyped, Bool.and_eq_true, beq_iff_eq] at hty
    rw [hty.1, hty.2] at hm
    obtain ⟨e, eq⟩ := List.length_eq_one_iff.mp hf.1.1.2
    rw [eq] at hm ⊢
    rw [← List.mem_singleton.mp hm]

/-- An ordinary goto follows a graph edge. A self transfer restarts
at zero, independently of the node's list of successors. -/
theorem target [DecidableEq Ty] {tc : TypeCells Ty} {prog : OwnProgram Ty} {fn j : Nat} {b : Body Ty}
    {node : Node Ty} {pr : Nat → Query Ty → Bool} {nodeOf : P → Option (Nat × Nat)}
    {val : Valuation} {a : AState Ty} {store : Store} {act : ActId} {next : P}
    (hn : b.nodes[j]? = some node)
    (h : controlMatches (ctxAt tc pr b j) fn prog nodeOf val a node.evs store act (.goto next) = true)
    (hs : node.transfers = true → node.evs = [.transfer fn b.params.length]) :
    ∃ k, nodeOf next = some (fn, k) ∧
      ((node.transfers = false ∧ (k ∈ node.succ ∨ node.back = some k)) ∨
        (node.transfers = true ∧ k = 0)) := by
  unfold controlMatches at h
  generalize nodeReleases (ctxAt tc pr b j) a node.evs = pair at h
  obtain ⟨_, _⟩ := pair
  replace h := (Bool.and_eq_true_iff.mp h).2
  cases ht : node.transfers with
  | true =>
    rw [hs ht] at h
    exact ⟨0, by simpa using h, .inr ⟨rfl, rfl⟩⟩
  | false =>
    have he : ∀ f n, node.evs.getLast? ≠ some (.transfer f n) := by
      intro f n hl
      have hm : Ev.transfer f n ∈ node.evs := by
        have mem : ∀ l : List (Ev Ty), l.getLast? = some (.transfer f n) → Ev.transfer f n ∈ l := by
          intro l
          induction l with
          | nil => simp
          | cons x xs ih =>
            cases xs with
            | nil => simp [eq_comm]
            | cons y ys => exact fun h => List.mem_cons_of_mem x (ih h)
        exact mem _ hl
      have hyes : node.transfers = true := List.any_eq_true.mpr ⟨_, hm, rfl⟩
      simp [ht] at hyes
    cases hp : nodeOf next with
    | none =>
      split at h
      · rename_i f n hl
        exact False.elim (he f n hl)
      · simp [hp] at h
    | some pair =>
      obtain ⟨g, k⟩ := pair
      have hh : g = fn ∧ (k ∈ node.succ ∨ node.back = some k) := by
        split at h
        · rename_i f n hl
          exact False.elim (he f n hl)
        · simpa [hp, ctxAt, hn] using (Bool.and_eq_true_iff.mp h).2
      exact ⟨k, by simp [hh.1], .inl ⟨rfl, hh.2⟩⟩

/-! ## Parameters on re-entry -/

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

private theorem same_ref {a b : Held} (h : a.sameRef b = true) :
    a = b ∧ a.targets.isSome = true := by
  cases a <;> cases b <;> simp [Held.sameRef, Held.targets, Held.base, Held.selectors] at h ⊢ <;> grind

/-- Extract the row facts from realization once, for the history and the
proof of agreement at re-entry. -/
def TransferRow.ofStep {C : Type} [Code C P] [DecidableEq Ty] (R : Realized C P Ty)
    {m : Machine P} (s : StrandId) {st : Strand P} {f : Frame P} {fn : Nat} (j : Nat)
    {b : Body Ty} {a : AState Ty} {node : Node Ty} {store : Store} {evs : List RowEvent} {n : P}
    (real : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    (record : m.record = true) (hb : R.prog[fn]? = some b)
    (transfers : node.transfers = true) (single : node.evs = [.transfer fn b.params.length])
    (res : R.result m st f = .ok store evs (.goto n))
    (acts : stepActs (ctxAt R.tc (R.pr fn) b j) fn R.prog R.nodeOf st.frames (R.val m f)
      m.store f.act (rowStoreBefore R.code m st f) a node store evs (.goto n) = true)
    (leaves : stepLeaves (ctxAt R.tc (R.pr fn) b j) R.prog (R.val m f) m.store f.act
      (rowStoreBefore R.code m st f) a node store evs (.goto n) = true) : TransferRow P Ty := by
  have names : namesFormed R.prog = true := real.2.2.2.2.2.2.2.2.1
  have namesB := List.all_eq_true.mp names b (List.mem_of_getElem? hb)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at namesB
  have en := (stepLeaves_parts leaves).entryHeld
  have tr := (stepLeaves_parts leaves).transferLeaves
  simp only [stepActs, Bool.and_eq_true] at acts
  have ac := acts.1.2
  rw [single] at ac en tr
  refine {
    c := ctxAt R.tc (R.pr fn) b j, fn, a, val := R.val m f, m, s, act := f.act,
    store, stores := rowStoreBefore R.code m st f, es := evs, reach := st.reach,
    row := Code.rowAt R.code f.point f.act, next := n, record, distinct := namesB.1,
    names := ?_, run := res, matchesRow := ?_, binds := ?_, entry := en, passed := tr }
  · intro x ty mode hmem
    have hh := List.all_eq_true.mp namesB.2 x
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr
        ⟨(x, ty, mode), List.mem_append_left _ hmem, rfl⟩)))
    simpa using hh
  · simpa only [nodeAccesses, nodeAccessesFrom, List.append_nil, Control.pendingDest, ctxAt] using ac
  · intro x ty hparam u v hmem hu
    have hc := List.all_eq_true.mp acts.1.1.1 (.access u v) hmem
    have hit : (b.params.any fun (y, _, mode) => mode == .ref && u.place == Place.binding f.act y) = true :=
      List.any_eq_true.mpr ⟨(x, ty, .ref), hparam, by simp [hu]⟩
    simpa [transfers, hit, ctxAt] using hc

namespace TransferRow

variable [DecidableEq Ty] (d : TransferRow P Ty) {x : String} {t : Ty} {mode : BindMode} {i : Nat}

private theorem param (hp : (x, t, mode) ∈ d.c.body.params) :
    d.c.body.decl? x = some (t, mode) ∧
      ∃ i, d.c.body.params.findIdx? (·.1 == x) = some i ∧
        d.c.body.params[i]? = some (x, t, mode) := by
  have hd := d.distinct
  unfold Body.boundNames at hd
  obtain ⟨hf, hi⟩ := lookup_param _ d.c.body.locals (List.nodup_append.mp hd).1 hp
  exact ⟨by rw [Body.decl?, hf]; rfl, hi⟩

/-- The old argument, the new parameter and the new entry copy hold
the very same reference, including the base of an empty range. -/
theorem reference (hi : d.c.body.params[i]? = some (x, t, .ref)) :
    ∃ h, d.m.store.root? (.binding d.act (tempName "arg" i)) = some h ∧
      d.store.root? (.binding d.act x) = some h ∧
      d.store.root? (.binding d.act (entryName x)) = some h ∧ h.targets.isSome = true := by
  have h := d.passed
  have e := d.entry
  unfold transferLeaves at h
  unfold entryHeld at e
  have pass := List.all_eq_true.mp h i (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hi).1)
  have en := List.all_eq_true.mp e (x, t, .ref) (List.mem_of_getElem? hi)
  rw [hi] at pass
  cases ha : d.store.root? (.binding d.act x) with
  | none => simp [ha] at pass
  | some a =>
    cases hb : d.m.store.root? (.binding d.act (tempName "arg" i)) with
    | none => simp [ha, hb] at pass
    | some b =>
      obtain ⟨hab, ok⟩ := same_ref (a := a) (b := b) (by simpa [ha, hb] using pass)
      subst b
      cases hc : d.store.root? (.binding d.act (entryName x)) with
      | none => simp [ha, hc] at en
      | some c =>
        have eq := (same_ref (a := a) (b := c) (by simpa [ha, hc] using en)).1
        exact ⟨a, rfl, rfl, by rw [eq], ok⟩

/-! ## The whole-root operations of the transfer -/

omit [DecidableEq Ty] in
private theorem matched {tc : TypeCells Ty} {val : Valuation} {st : Store} {bf : Nat → Option Store}
    {act : ActId} {us : List Access} {vs : List (SAccess Ty)}
    (h : accessesMatch tc val st bf act [] us vs = true) :
    (∀ u ∈ us, ∃ v ∈ vs, ∃ now, accessMatches tc val st now act [] u v = true) ∧
    (∀ v ∈ vs, ∃ u ∈ us, ∃ now, accessMatches tc val st now act [] u v = true) := by
  induction us generalizing vs bf with
  | nil => cases vs <;> simp [accessesMatch] at h ⊢
  | cons u us ih =>
    cases vs with
    | nil => cases h
    | cons v vs =>
      obtain ⟨hv, hs⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨now, _, hv⟩ := any_witness hv
      obtain ⟨toStatic, toMachine⟩ := ih hs
      constructor
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | hm
        · exact ⟨v, List.mem_cons_self, now, hv⟩
        obtain ⟨b, hb, ok⟩ := toStatic _ hm
        exact ⟨b, List.mem_cons_of_mem _ hb, ok⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | hm
        · exact ⟨u, List.mem_cons_self, now, hv⟩
        obtain ⟨b, hb, ok⟩ := toMachine _ hm
        exact ⟨b, List.mem_cons_of_mem _ hb, ok⟩

omit [DecidableEq Ty] in
private theorem at_binding {tc : TypeCells Ty} {val : Valuation} {st now : Store} {act : ActId}
    {u : Access} {k : AccessKind} {y : String}
    (h : accessMatches tc val st now act [] u ⟨k, [bindingLoc y], false, none⟩ = true) :
    u.kind = k ∧ u.place = Place.binding act y := by
  simp only [accessMatches, Bool.and_eq_true, List.any_cons, List.any_nil, Bool.or_false] at h
  exact ⟨beq_iff_eq.mp h.1.1.1,
    by simpa [bindingLoc, concretizesB, concretize, rootSel, Sel.places] using h.2.1⟩

/-- Every access of a transfer's row consumes an argument temporary or
writes a binding of the body's names. -/
theorem shape {u : Access} (hu : u ∈ RowEvent.accesses d.es) :
    (u.kind = .consume ∧ ∃ j, u.place = Place.binding d.act (tempName "arg" j)) ∨
    (u.kind = .write ∧ ∃ y ∈ d.c.body.boundNames, u.place = Place.binding d.act y) := by
  obtain ⟨v, hv, _, ok⟩ := (matched d.matchesRow).1 u hu
  simp only [evAccesses] at hv
  obtain ⟨j, hj, hv⟩ := List.mem_flatMap.mp hv
  have lt := List.mem_range.mp hj
  have hp := List.getElem?_eq_getElem lt
  generalize d.c.body.params[j] = p at hp
  obtain ⟨y, ty, m⟩ := p
  rw [hp] at hv
  rcases List.mem_cons.mp hv with rfl | hw
  · have h := at_binding ok
    exact .inl ⟨h.1, j, h.2⟩
  have hy : y ∈ d.c.body.boundNames :=
    List.mem_append_left _ (List.mem_map.mpr ⟨_, List.mem_of_getElem? hp, rfl⟩)
  cases m with
  | own =>
    rw [List.mem_singleton.mp hw] at ok
    have h := at_binding ok
    exact .inr ⟨h.1, y, hy, h.2⟩
  | ref =>
    rcases List.mem_cons.mp hw with rfl | he
    · have h := at_binding ok
      exact .inr ⟨h.1, y, hy, h.2⟩
    · rw [List.mem_singleton.mp he] at ok
      have h := at_binding ok
      have hm : entryName y ∈ d.c.body.boundNames := List.mem_append_right _
        (List.mem_map.mpr ⟨(y, ty, .ref), List.mem_filter.mpr ⟨List.mem_of_getElem? hp, rfl⟩, rfl⟩)
      exact .inr ⟨h.1, entryName y, hm, h.2⟩

private theorem consumes (hi : i < d.c.body.params.length) :
    ∃ u ∈ RowEvent.accesses d.es, u.place = Place.binding d.act (tempName "arg" i) := by
  have hm : (⟨.consume, [bindingLoc (tempName "arg" i)], false, none⟩ : SAccess Ty) ∈
      evAccesses d.c d.a 0 (.transfer d.fn d.c.body.params.length) :=
    List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩
  obtain ⟨u, hu, _, ok⟩ := (matched d.matchesRow).2 _ hm
  exact ⟨u, hu, (at_binding ok).2⟩

private theorem writes (hp : (x, t, .ref) ∈ d.c.body.params) :
    ∃ u ∈ RowEvent.accesses d.es, u.place = Place.binding d.act x := by
  obtain ⟨_, j, _, hj⟩ := d.param hp
  have hm : (⟨.write, [bindingLoc x], false, none⟩ : SAccess Ty) ∈
      evAccesses d.c d.a 0 (.transfer d.fn d.c.body.params.length) := by
    simp only [evAccesses]
    refine List.mem_flatMap.mpr ⟨j, List.mem_range.mpr (List.getElem?_eq_some_iff.mp hj).1, ?_⟩
    rw [hj]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  obtain ⟨u, hu, _, ok⟩ := (matched d.matchesRow).2 _ hm
  exact ⟨u, hu, (at_binding ok).2⟩


/-- A binding in this row with no later binding of that root. -/
private def Logged (es : List RowEvent) (r : Root) (ts : List Place) (base : RefSupport) : Prop :=
  ∃ before after, es = before ++ .refBind r ts base :: after ∧
    ∀ us b, RowEvent.refBind r us b ∉ after

private theorem Logged.append {es extra : List RowEvent} {r : Root} {ts : List Place} {base : RefSupport}
    (h : Logged es r ts base) (hn : ∀ us b, RowEvent.refBind r us b ∉ extra) :
    Logged (es ++ extra) r ts base := by
  obtain ⟨pre, post, rfl, hpost⟩ := h
  refine ⟨pre, post ++ extra, by simp, ?_⟩
  exact fun us b hm => (List.mem_append.mp hm).elim (hpost us b) (hn us b)

/-- For a root touched by the row, keep its last operation. For a write
to a reference parameter keep its binding event too. The range invariant
quantifies over the raw list, so also track which pairs are new. -/
private def Effect (q : Root) (s : Store) (es : List RowEvent) : Prop :=
  (∀ h, (q, h) ∈ s.roots → (q, h) ∈ d.m.store.roots ∨
    (s.root? q = some h ∧ ∃ y ∈ d.c.body.boundNames, q = .binding d.act y)) ∧
  ((s.root? q = d.m.store.root? q ∧ ∀ u ∈ RowEvent.accesses es, u.place.root ≠ q) ∨
   (s.root? q = none ∧ ∃ j, q = .binding d.act (tempName "arg" j)) ∨
    ∃ y ∈ d.c.body.boundNames, q = .binding d.act y ∧
      ∀ ty, (y, ty, .ref) ∈ d.c.body.params → ∀ h, s.root? q = some h →
        ∀ ts, h.targets = some ts → Logged es q ts h.support)

private theorem keep {q r : Root} {s s' : Store} {es extra : List RowEvent}
    (ih : d.Effect q s es) (ne : r ≠ q)
    (update : s' = s ∨ ∃ v, s' = s.setRoot r v)
    (touch : ∀ u ∈ RowEvent.accesses extra, u.place.root = r)
    (hn : ∀ us b, RowEvent.refBind q us b ∉ extra) :
    d.Effect q s' (es ++ extra) := by
  have same : s'.root? q = s.root? q ∧ ∀ h, (q, h) ∈ s'.roots → (q, h) ∈ s.roots := by
    rcases update with rfl | ⟨v, rfl⟩
    · exact ⟨rfl, fun _ h => h⟩
    refine ⟨Store.root?_setRoot_other _ _ ne.symm, ?_⟩
    intro h hm
    cases v with
    | none => exact (List.mem_filter.mp hm).1
    | some w =>
      rcases List.mem_cons.mp hm with eq | hm
      · exact False.elim (ne (Prod.mk.inj eq).1.symm)
      · exact (List.mem_filter.mp hm).1
  unfold Effect
  rw [same.1]
  refine ⟨fun h hm => ih.1 h (same.2 h hm), ?_⟩
  rcases ih.2 with ⟨hp, hu⟩ | clear | ⟨y, hy, eq, log⟩
  · refine .inl ⟨hp, ?_⟩
    intro u hm
    unfold RowEvent.accesses at hm
    rw [List.filterMap_append] at hm
    rcases List.mem_append.mp hm with he | he
    · exact hu _ he
    · exact fun e => ne ((touch u he).symm.trans e)
  · exact .inr (.inl clear)
  · exact .inr (.inr ⟨y, hy, eq, fun ty p h hh ts ht => (log ty p h hh ts ht).append hn⟩)

private theorem set_pair {s : Store} {q : Root} {v : Option Held} {h : Held}
    (hm : (q, h) ∈ (s.setRoot q v).roots) : v = some h := by
  cases v with
  | none => simpa using (List.mem_filter.mp hm).2
  | some w =>
    rcases List.mem_cons.mp hm with eq | hm
    · cases eq; rfl
    · simpa using (List.mem_filter.mp hm).2

private theorem effects (q : Root) : d.Effect q d.store d.es := by
  refine execRow_induction _ _ _ _ _ _ d.run (d.Effect q)
    ⟨fun _ hm => .inl hm, .inl ⟨rfl, by simp [RowEvent.accesses]⟩⟩ ?_
  intro row s es u extra next s' _ move rest ih
  obtain ⟨tail, events⟩ := own_execRow_extends _ _ _ _ _ _ _ rest
  have one := move.one_access
  have hu : u ∈ RowEvent.accesses d.es := by
    rw [events]
    unfold RowEvent.accesses at one ⊢
    rw [List.filterMap_append, List.filterMap_append, one]
    simp
  have shape := d.shape hu
  have whole : u.place = ⟨u.place.root, []⟩ := by
    rcases shape with ⟨_, _, hp⟩ | ⟨_, _, _, hp⟩ <;> rw [hp] <;> rfl
  by_cases eq : u.place.root = q
  · have place : u.place = ⟨q, []⟩ := whole.trans (by rw [eq])
    cases move with
    | read ha =>
      rcases shape with ⟨hk, _⟩ | ⟨hk, _⟩ <;> simp [ha] at hk
    | consume ha _ _ hp =>
      rcases shape with ⟨_, j, hj⟩ | ⟨hk, _⟩
      · rw [place, Store.put_root] at hp
        cases hp
        refine ⟨?_, .inr (.inl ⟨Store.root?_setRoot_self .., j, eq.symm.trans (congrArg Place.root hj)⟩)⟩
        intro h hm
        cases set_pair hm
      · simp [ha] at hk
    | @write _ v _ _ _ _ ha _ hp =>
      rcases shape with ⟨hk, _⟩ | ⟨_, y, hy, hplace⟩
      · simp [ha] at hk
      have hq : q = .binding d.act y := eq.symm.trans (congrArg Place.root hplace)
      rw [place, Store.put_root] at hp
      cases hp
      refine ⟨fun h hm => .inr ⟨(Store.root?_setRoot_self ..).trans (set_pair hm), y, hy, hq⟩,
        .inr (.inr ⟨y, hy, hq, ?_⟩)⟩
      intro ty _ h hh ts ht
      rw [Store.root?_setRoot_self] at hh
      cases hh
      refine ⟨es ++ [.access u none], [], ?_, by simp⟩
      simp [RowEvent.ofWrite, place, ht]
    | @claim _ _ _ _ _ _ value _ ha _ _ _ hp =>
      rcases shape with ⟨hk, _⟩ | ⟨_, y, hy, hplace⟩
      · simp [ha] at hk
      have hq : q = .binding d.act y := eq.symm.trans (congrArg Place.root hplace)
      have notRef : ∀ ty, (y, ty, BindMode.ref) ∉ d.c.body.params := by
        intro ty p
        have mem : RowEvent.access u value ∈ d.es := by rw [events]; simp
        have no := d.binds y ty p u value mem hplace
        simp [ha] at no
      refine ⟨?_, .inr (.inr ⟨y, hy, hq, fun ty p => False.elim (notRef ty p)⟩)⟩
      cases value with
      | none => cases hp; exact ih.1
      | some v =>
        change s.put u.place (some v) = some s' at hp
        rw [place, Store.put_root] at hp
        cases hp
        exact fun h hm => .inr ⟨(Store.root?_setRoot_self ..).trans (set_pair hm), y, hy, hq⟩
  · apply d.keep ih eq
    · cases move with
      | read => exact .inl rfl
      | consume _ _ _ hp =>
        rw [whole, Store.put_root] at hp
        exact .inr ⟨_, (Option.some.inj hp).symm⟩
      | write _ _ hp =>
        rw [whole, Store.put_root] at hp
        exact .inr ⟨_, (Option.some.inj hp).symm⟩
      | @claim _ _ _ _ _ _ value _ _ _ _ _ hp =>
        cases value with
        | none => exact .inl (Option.some.inj hp).symm
        | some v =>
          change s.put u.place (some v) = some s' at hp
          rw [whole, Store.put_root] at hp
          exact .inr ⟨_, (Option.some.inj hp).symm⟩
    · rw [one]
      exact fun _ hm => congrArg (fun a : Access => a.place.root) (List.mem_singleton.mp hm)
    · intro us b
      cases move with
      | write => unfold RowEvent.ofWrite; split <;> simp [Ne.symm eq]
      | _ => simp


private theorem arg_name (j : Nat) : isArgName (tempName "arg" j) = true := by
  apply String.startsWith_string_iff.mpr
  refine ⟨(toString j).toList, ?_⟩
  change "$arg".toList ++ (toString j).toList = ("$arg" ++ toString j).toList
  simp

private theorem arg_not_bound (j : Nat) : tempName "arg" j ∉ d.c.body.boundNames := by
  have dollar : (tempName "arg" j).startsWith "$" = true := by
    apply String.startsWith_string_iff.mpr
    refine ⟨"arg".toList ++ (toString j).toList, ?_⟩
    change "$".toList ++ ("arg".toList ++ (toString j).toList) = ("$arg" ++ toString j).toList
    rw [String.toList_append, ← List.append_assoc]
    rfl
  have other : isEntryName (tempName "arg" j) = false := by
    change isEntryName ("$arg" ++ toString j) = false
    rw [isEntryName, String.toList_append]
    rfl
  intro hm
  rcases List.mem_append.mp hm with param | entry
  · obtain ⟨⟨y, ty, m⟩, hp, he⟩ := List.mem_map.mp param
    change y = tempName "arg" j at he
    have name := d.names y ty m hp
    simp [he, machineName, dollar] at name
  · obtain ⟨p, _, he⟩ := List.mem_map.mp entry
    rw [← he, ov_isEntryName] at other
    cases other

/-- The row takes what each argument temporary held. -/
theorem cleared (hi : i < d.c.body.params.length) :
    d.store.root? (.binding d.act (tempName "arg" i)) = none := by
  rcases (d.effects (.binding d.act (tempName "arg" i))).2 with ⟨_, no⟩ | ⟨empty, _⟩ | ⟨y, hy, eq, _⟩
  · obtain ⟨u, hu, he⟩ := d.consumes hi
    exact False.elim (no u hu (congrArg Place.root he))
  · exact empty
  · exact False.elim (d.arg_not_bound i ((Root.binding.inj eq).2.symm ▸ hy))

private theorem logged (hp : (x, t, .ref) ∈ d.c.body.params) {h : Held}
    (hh : d.store.root? (.binding d.act x) = some h) {ts : List Place}
    (ht : h.targets = some ts) : Logged d.es (.binding d.act x) ts h.support := by
  rcases (d.effects (.binding d.act x)).2 with ⟨_, no⟩ | ⟨empty, _⟩ | ⟨y, _, eq, log⟩
  · obtain ⟨u, hu, he⟩ := d.writes hp
    exact False.elim (no u hu (congrArg Place.root he))
  · rw [hh] at empty; cases empty
  · cases eq
    exact log t hp h hh ts ht

/-- A root outside the activation keeps what it held. -/
theorem outside_root {q : Place} (ho : outsideAct d.act q = true) :
    d.store.root? q.root = d.m.store.root? q.root := by
  rcases (d.effects q.root).2 with ⟨eq, _⟩ | ⟨_, j, eq⟩ | ⟨y, _, eq, _⟩
  · exact eq
  · simp [outsideAct, eq] at ho
  · simp [outsideAct, eq] at ho

/-- A reference a binding of the activation holds after the row was there
before it, or the binding is a reference parameter or an entry copy: the row
passes a value parameter an owned value (`transferLeaves`). -/
theorem refs {h : Held} (hh : d.store.root? (.binding d.act x) = some h) (ref : h.targets.isSome = true) :
    d.m.store.root? (.binding d.act x) = some h ∨ (∃ t, d.c.body.decl? x = some (t, .ref)) ∨
      ∃ y, x = entryName y := by
  rcases (d.effects (.binding d.act x)).2 with ⟨same, _⟩ | ⟨empty, _⟩ | ⟨y, hy, eq, _⟩
  · exact .inl (same.symm.trans hh)
  · rw [hh] at empty
    cases empty
  · rw [← (Root.binding.inj eq).2] at hy
    unfold Body.boundNames at hy
    rcases List.mem_append.mp hy with param | entry
    · obtain ⟨⟨y, ty, mode⟩, hp, he⟩ := List.mem_map.mp param
      change y = x at he
      subst y
      obtain ⟨decl, j, _, hj⟩ := d.param hp
      cases mode with
      | ref => exact .inr (.inl ⟨ty, decl⟩)
      | own =>
        have pass := d.passed
        unfold transferLeaves at pass
        have fit := List.all_eq_true.mp pass j (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hj).1)
        cases h with
        | owned v => simp [Held.targets] at ref
        | _ => simp [hj, holdsFitExcept, exemptUnder, Place.binding, Store.get?_root, hh] at fit
    · obtain ⟨p, _, he⟩ := List.mem_map.mp entry
      exact .inr (.inr ⟨p.1, he.symm⟩)

private theorem at_destination (hx : x ∈ d.c.body.boundNames) {h : Held}
    (hh : d.store.root? (.binding d.act x) = some h) :
    (∃ ty, (x, ty, BindMode.own) ∈ d.c.body.params ∧ ∃ v, h = .owned v) ∨
    (∃ (j : Nat) (y : String) (ty : Ty), d.c.body.params[j]? = some (y, ty, .ref) ∧
      d.m.store.root? (.binding d.act (tempName "arg" j)) = some h ∧ h.targets.isSome = true) := by
  rcases List.mem_append.mp hx with param | entry
  · obtain ⟨⟨y, ty, mode⟩, hp, he⟩ := List.mem_map.mp param
    change y = x at he
    subst y
    obtain ⟨_, j, _, hj⟩ := d.param hp
    cases mode with
    | ref =>
      obtain ⟨w, hw, bound, _, ok⟩ := d.reference hj
      rw [hh] at bound
      cases bound
      exact .inr ⟨j, _, _, hj, hw, ok⟩
    | own =>
      have pass := d.passed
      unfold transferLeaves at pass
      have fit := List.all_eq_true.mp pass j (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hj).1)
      refine .inl ⟨ty, hp, ?_⟩
      cases h with
      | owned v => exact ⟨v, rfl⟩
      | _ => simp [hj, holdsFitExcept, exemptUnder, Place.binding, Store.get?_root, hh] at fit
  · obtain ⟨⟨y, ty, mode⟩, hp, he⟩ := List.mem_map.mp entry
    obtain ⟨hm, hr⟩ := List.mem_filter.mp hp
    have eq : mode = .ref := beq_iff_eq.mp hr
    subst mode
    change entryName y = x at he
    subst x
    obtain ⟨_, j, _, hj⟩ := d.param hm
    obtain ⟨w, hw, _, held, ok⟩ := d.reference hj
    rw [hh] at held
    cases held
    exact .inr ⟨j, _, _, hj, hw, ok⟩

/-- A reference an entry binding holds after the row was there before it, or
was the argument temporary of a reference parameter. -/
theorem entry_refs {h : Held} (hh : d.store.root? (.binding d.act (entryName x)) = some h)
    (ref : h.targets.isSome = true) :
    d.m.store.root? (.binding d.act (entryName x)) = some h ∨
      ∃ (j : Nat) (y : String) (ty : Ty), d.c.body.params[j]? = some (y, ty, .ref) ∧
        d.m.store.root? (.binding d.act (tempName "arg" j)) = some h := by
  rcases (d.effects (.binding d.act (entryName x))).2 with ⟨same, _⟩ | ⟨empty, _⟩ | ⟨y, hy, eq, _⟩
  · exact .inl (same.symm.trans hh)
  · rw [hh] at empty
    cases empty
  · rw [← (Root.binding.inj eq).2] at hy
    rcases d.at_destination hy hh with ⟨_, _, v, rfl⟩ | ⟨j, z, ty, hj, old, _⟩
    · simp [Held.targets] at ref
    · exact .inr ⟨j, z, ty, hj, old⟩

/-- A row that passes the parameters keeps every range reference at distinct
slots of its base: each reference it writes was one of its arguments. -/
theorem ranges (old : rangesWellFormed d.m.store = true) : rangesWellFormed d.store = true := by
  refine List.all_eq_true.mpr ?_
  rintro ⟨r, h⟩ hm
  rcases (d.effects r).1 h hm with was | ⟨hh, y, hy, rfl⟩
  · exact List.all_eq_true.mp old _ was
  rcases d.at_destination hy hh with ⟨_, _, v, rfl⟩ | ⟨j, _, _, _, hj, _⟩
  · rfl
  have ok := List.all_eq_true.mp old _ (ov_root?_mem hj)
  cases h <;> exact ok

end TransferRow

namespace Handoff

variable [DecidableEq Ty] (d : Handoff P Ty) {x : String} {t : Ty} {mode : BindMode} {i : Nat}

private theorem fits : fitsIn d.c.tc d.store d.c.body d.act [] (entryState d.c.body) = true := by
  have h := d.fit
  simp only [fitsIn, Bool.and_eq_true] at h ⊢
  refine ⟨⟨List.all_eq_true.mpr ?_, h.1.2⟩, h.2⟩
  intro y hy
  obtain ⟨u, hu⟩ := (entry_live _ _).mp hy
  obtain ⟨decl, j, _, hj⟩ := d.toTransferRow.param hu
  have hp := d.passed
  unfold transferLeaves at hp
  have fit := List.all_eq_true.mp hp j (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hj).1)
  simpa [decl, hj] using fit

/-- The zip compares entries to entries and temporaries to temporaries.
Its second pair before the row becomes its first pair on re-entry. -/
private theorem rows_apart : rowsApartHeld d.store d.c.body d.act = true := by
  have hb := d.before
  simp only [frameAgrees, Bool.and_eq_true] at hb
  have old := hb.1.2.1.1
  simp only [rowsApartHeld, List.all_eq_true, Bool.or_eq_true] at old ⊢
  intro e he
  rcases old e he with read | write
  · exact .inl read
  right
  intro f hf
  rcases write f hf with same | apart
  · exact .inl same
  right
  obtain ⟨u, hu⟩ := d.rows e he
  obtain ⟨v, hv⟩ := d.rows f hf
  obtain ⟨_, j, hj, gj⟩ := d.toTransferRow.param hu
  obtain ⟨_, k, hk, gk⟩ := d.toTransferRow.param hv
  obtain ⟨a, ha, _, ea, _⟩ := d.toTransferRow.reference gj
  obtain ⟨b, hb, _, eb, _⟩ := d.toTransferRow.reference gk
  have cj := d.toTransferRow.cleared (List.getElem?_eq_some_iff.mp gj).1
  have ck := d.toTransferRow.cleared (List.getElem?_eq_some_iff.mp gk).1
  simp [hj, hk, List.zip, ha, hb] at apart
  simpa [hj, hk, List.zip, ea, eb, cj, ck] using apart.2


/-! ## Values and owners left in the activation -/

private theorem root_mem {s : Store} {a : ActId} {y : String} {h : Held}
    (hh : s.root? (.binding a y) = some h) : Root.binding a y ∈ s.activationRoots a :=
  List.mem_filterMap.mpr ⟨_, ov_root?_mem hh, by simp⟩

private theorem input_root {r : Root} {h : Held} (hm : (r, h) ∈ d.m.store.roots) :
    passedOutside d.act (r, h) = true ∧ rangeHeldOk (r, h) = true := by
  have hb := d.before
  simp only [frameAgrees, heldWellFormed, Bool.and_eq_true] at hb
  have hw := hb.1.2.2
  exact ⟨List.all_eq_true.mp hw.1 _ hm, List.all_eq_true.mp hw.2 _ hm⟩

private theorem argument_outside {h : Held}
    (hh : d.m.store.root? (.binding d.act (tempName "arg" i)) = some h) :
    (h.targets.getD []).all (outsideAct d.act) = true ∧
      h.support.places.all (outsideAct d.act) = true := by
  have ho := (d.input_root (ov_root?_mem hh)).1
  have ne : (d.act != d.act) = false := by simp
  simp only [passedOutside, TransferRow.arg_name, Bool.or_true, Bool.not_true, ne,
    Bool.false_or, Bool.and_eq_true] at ho
  exact ho

private theorem well_formed : heldWellFormed d.store d.act = true := by
  suffices ∀ p ∈ d.store.roots, passedOutside d.act p = true ∧ rangeHeldOk p = true from
    Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr (fun p h => (this p h).1),
      List.all_eq_true.mpr (fun p h => (this p h).2)⟩
  rintro ⟨r, h⟩ hm
  rcases (d.toTransferRow.effects r).1 h hm with old | ⟨hh, y, hy, rfl⟩
  · exact d.input_root old
  rcases d.toTransferRow.at_destination hy hh with ⟨_, _, v, rfl⟩ | ⟨j, _, _, _, hj, _⟩
  · simp [passedOutside, Held.targets, Held.support, Held.base, Held.selectors, RefSupport.places, rangeHeldOk]
  have ho := d.argument_outside hj
  have hr := (d.input_root (ov_root?_mem hj)).2
  refine ⟨?_, ?_⟩
  · exact Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ho))
  · cases h <;> exact hr

private theorem old_owner {h : Held} (hh : d.store.root? (.binding d.act x) = some h)
    (old : d.m.store.root? (.binding d.act x) = some h) (work : h.releaseWork = true) : False := by
  have hb := d.before
  simp only [frameAgrees, Bool.and_eq_true] at hb
  have live := hb.1.1.2
  simp only [ownersLive, Bool.and_eq_true] at live
  have may := List.all_eq_true.mp live.1 _ (root_mem old)
  cases hd : d.c.body.decl? x with
  | none =>
    simp [old, hd, work] at may
    obtain ⟨j, hj, he⟩ := may
    subst x
    rw [d.toTransferRow.cleared hj] at hh
    cases hh
  | some p =>
    obtain ⟨u, m⟩ := p
    cases m with
    | ref => simp [old, hd, work] at may
    | own =>
      have hx : x ∈ d.a.live := by simpa [old, hd, work] using may
      have prim := d.oldLive x hx u hd
      have notHandle := d.cells.primitive_not_handle u prim
      have ok := d.fit
      simp only [fitsIn, Bool.and_eq_true] at ok
      have fit := List.all_eq_true.mp ok.1.1 _ hx
      cases h with
      | owned v =>
        cases v <;> first
          | (cases work; done)
          | simp [hd, holdsFitExcept, exemptUnder, Place.binding, Store.get?_root, hh,
              fitsTyExcept, fitsF, prim, notHandle] at fit
      | _ => cases work

private theorem owners : ownersLive d.store d.c.body d.act [] [] (entryState d.c.body) = true := by
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_, rfl⟩
  intro r hr
  have localRoot : ∃ y, r = .binding d.act y := by
    obtain ⟨⟨q, _⟩, _, eq⟩ := List.mem_filterMap.mp hr
    cases q <;> simp at eq
    obtain ⟨rfl, rfl⟩ := eq
    exact ⟨_, rfl⟩
  obtain ⟨y, rfl⟩ := localRoot
  cases hh : d.store.root? (.binding d.act y) with
  | none => rfl
  | some h =>
    cases work : h.releaseWork with
    | false => simp [work]
    | true =>
      rcases (d.toTransferRow.effects (.binding d.act y)).2 with ⟨eq, _⟩ | ⟨empty, _⟩ | ⟨z, hz, eq, _⟩
      · exact False.elim (d.old_owner hh (eq.symm.trans hh) work)
      · rw [hh] at empty; cases empty
      · cases eq
        rcases d.toTransferRow.at_destination hz hh with ⟨u, hu, _⟩ | ⟨_, _, _, _, _, ref⟩
        · have live := (entry_live d.c.body _).mpr ⟨u, hu⟩
          simp [(d.toTransferRow.param hu).1, live]
        · cases h <;> first | cases work | cases ref


/-! ## The targets passed to the next invocation -/

private theorem arg_index {n j : Nat} (hj : j < n) :
    (List.range n).find? (tempName "arg" · == tempName "arg" j) = some j := by
  cases he : (List.range n).find? (tempName "arg" · == tempName "arg" j) with
  | none =>
    have hn := List.find?_eq_none.mp he j (List.mem_range.mpr hj)
    simp at hn
  | some k =>
    have same : tempName "arg" k = tempName "arg" j := by simpa using List.find?_some he
    exact congrArg some (Nat.repr_inj.mp ((String.append_right_inj ("$" ++ "arg")).mp same))

private theorem typed_outside {q : Place} (ho : outsideAct d.act q = true) (ty : Ty) :
    typedAt d.c.tc d.store d.rt ty q = typedAt d.c.tc d.m.store d.rt ty q := by
  have same : ∀ u, typeUnder d.c.tc d.store u ⟨q.root, []⟩ q =
      typeUnder d.c.tc d.m.store u ⟨q.root, []⟩ q := by
    intro u
    simp only [typeUnder, Store.get?_root, d.toTransferRow.outside_root ho]
  unfold typedAt
  cases hr : q.root <;> rw [hr] at same <;> simp only [same]

/-- Both names of each transferred reference inherit the typed positions
of the argument, including those of parameters the row does not reach. -/
private theorem typed_copy (hi : d.c.body.params[i]? = some (x, t, .ref)) {h : Held}
    (hh : d.m.store.root? (.binding d.act (tempName "arg" i)) = some h) {y : String}
    (hy : d.store.root? (.binding d.act y) = some h) :
    bindingTyped d.c.tc d.store d.rt d.act t y = true := by
  have hb := d.before
  simp only [frameAgrees, refsTyped, Bool.and_eq_true] at hb
  have old := List.all_eq_true.mp hb.1.2.1.2.1 i (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hi).1)
  rw [hi] at old
  have typed := (Bool.and_eq_true_iff.mp old).2
  have outside := (d.argument_outside hh).1
  unfold bindingTyped at typed ⊢
  rw [hh] at typed
  rw [hy]
  cases h with
  | owned => rfl
  | ref q =>
    have ho : outsideAct d.act q = true := by simpa [Held.targets] using outside
    exact (d.typed_outside ho t).trans typed
  | range b es =>
    simp only [Held.targets, Option.getD_some] at outside
    cases he : d.c.tc.elem t with
    | none => simp [he] at typed
    | some u =>
      have ht : es.all (typedAt d.c.tc d.m.store d.rt u) = true := by simpa [he] using typed
      exact List.all_eq_true.mpr fun q hm =>
        (d.typed_outside (List.all_eq_true.mp outside _ hm) u).trans (List.all_eq_true.mp ht _ hm)

private theorem typed : refsTyped d.c.tc d.store d.rt d.c.body d.act (entryState d.c.body) = true := by
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_, List.all_eq_true.mpr ?_⟩
  · intro j hj
    have lt := List.mem_range.mp hj
    have hi := List.getElem?_eq_getElem lt
    generalize d.c.body.params[j] = p at hi
    obtain ⟨y, u, m⟩ := p
    rw [hi]
    cases m with
    | own => rfl
    | ref =>
      obtain ⟨_, hh, _, he, _⟩ := d.toTransferRow.reference hi
      exact Bool.and_eq_true_iff.mpr ⟨Bool.or_eq_true_iff.mpr (.inr (d.typed_copy hi hh he)),
        by simp [bindingTyped, d.toTransferRow.cleared lt]⟩
  · intro holder hm
    obtain ⟨_, hp, _⟩ := entry_holder _ _ hm
    obtain ⟨decl, j, _, hj⟩ := d.toTransferRow.param hp
    obtain ⟨_, hh, hy, _, _⟩ := d.toTransferRow.reference hj
    apply Bool.or_eq_true_iff.mpr
    right
    rw [holderTyped, decl]
    exact d.typed_copy hj hh hy

/-- A read of a target outside this activation still finds the same
owned value. Existence also requires the root fact of the reached store. -/
private theorem target_fit {q : Place} (ho : outsideAct d.act q = true)
    (hf : holdsFitExcept d.c.tc d.m.store t q [] = true) :
    holdsFitExcept d.c.tc d.store t q [] = true ∧ d.store.placeExists q = true := by
  have get : d.store.get? q = d.m.store.get? q := by
    simp only [Store.get?, d.toTransferRow.outside_root ho]
  have fit : holdsFitExcept d.c.tc d.store t q [] = true := by
    unfold holdsFitExcept
    rw [get]
    exact hf
  refine ⟨fit, ?_⟩
  have root : ∀ r, (d.store.root? r).isSome = true → d.store.rootExists r = true := by
    intro r hr
    obtain ⟨h, hh⟩ := Option.isSome_iff_exists.mp hr
    exact d.roots r h (ov_root?_mem hh)
  cases hg : d.store.get? q with
  | none => simp [holdsFitExcept, exemptUnder, hg] at fit
  | some v =>
    cases v with
    | owned => exact (rel_placeExists_of_get root hg).1
    | _ => simp [holdsFitExcept, exemptUnder, hg] at fit

/-- The argument temporary of a reference parameter has its key sets live
where the frame agrees. They lie outside the activation, which is all the row
writes, so they are live after it. -/
theorem argument_keys (r : TransferRow P Ty) {rt : Root → Option Ty}
    (before : frameAgrees r.c.tc r.val r.m.store r.m.trace rt r.c.body r.act [] [] r.a = true)
    (hi : r.c.body.params[i]? = some (x, t, .ref)) {h : Held}
    (hh : r.m.store.root? (.binding r.act (tempName "arg" i)) = some h) :
    selectorRootsLive r.store h = true := by
  have hf := before
  simp only [frameAgrees, fitsIn, Bool.and_eq_true] at hf
  have fit := List.all_eq_true.mp hf.1.1.1.2 _ (root_mem hh)
  have index := arg_index (List.getElem?_eq_some_iff.mp hi).1
  have pair : h.targets.isSome = true →
      selFitsExcept r.c.tc r.m.store [] t h.sel? = true ∧ selectorRootsLive r.m.store h = true := by
    intro ref
    cases h with
    | owned => simp [Held.targets] at ref
    | ref | range => simpa [TransferRow.arg_name, index, hh, hi] using fit
  have live : selectorRootsLive r.m.store h = true := by
    cases h with
    | owned => rfl
    | ref | range => exact (pair rfl).2
  have hw := before
  simp only [frameAgrees, heldWellFormed, Bool.and_eq_true] at hw
  have ho := List.all_eq_true.mp hw.1.2.2.1 _ (ov_root?_mem hh)
  have ne : (r.act != r.act) = false := by simp
  simp only [passedOutside, TransferRow.arg_name, Bool.or_true, Bool.not_true, ne,
    Bool.false_or, Bool.and_eq_true] at ho
  apply List.all_eq_true.mpr
  intro q hq
  have off := List.all_eq_true.mp ho.2 q (List.mem_append_right h.base.toList hq)
  simpa only [Store.get?, r.outside_root off] using
    (show selectorBacked (r.m.store.get? q) = true from List.all_eq_true.mp live q hq)

private theorem selection (hi : d.c.body.params[i]? = some (x, t, .ref)) {h : Held}
    (hh : d.m.store.root? (.binding d.act (tempName "arg" i)) = some h)
    {ts : List Place} (ht : h.targets = some ts) :
    selFitsExcept d.c.tc d.store [] t h.sel? = true ∧ ts.all d.store.placeExists = true ∧
    selectorRootsLive d.store h = true := by
  have hb := d.before
  simp only [frameAgrees, fitsIn, Bool.and_eq_true] at hb
  have fit := List.all_eq_true.mp hb.1.1.1.2 _ (root_mem hh)
  have outside := (d.argument_outside hh).1
  rw [ht, Option.getD_some] at outside
  have index := arg_index (List.getElem?_eq_some_iff.mp hi).1
  have pair : selFitsExcept d.c.tc d.m.store [] t h.sel? = true ∧ selectorRootsLive d.m.store h = true := by
    cases h with
    | owned => cases ht
    | ref | range => simpa [TransferRow.arg_name, index, hh, hi] using fit
  have live := argument_keys d.toTransferRow d.before hi hh
  replace fit := pair.1
  rw [← and_assoc]
  refine ⟨?_, live⟩
  cases h with
  | owned => cases ht
  | ref q =>
    cases ht
    have old : holdsFitExcept d.c.tc d.m.store t q [] = true := by
      simpa [TransferRow.arg_name, index, hh, hi, Held.sel?, selFitsExcept] using fit
    have ok := d.target_fit (q := q) (by simpa using outside) old
    exact ⟨ok.1, by simp [ok.2]⟩
  | range b es =>
    have eq : es = ts := Option.some.inj ht
    subst ts
    cases he : d.c.tc.rangeElem? t with
    | none => simp [TransferRow.arg_name, index, hh, hi, Held.sel?, selFitsExcept, he] at fit
    | some u =>
      have old : (es.all fun q => holdsFitExcept d.c.tc d.m.store u q []) = true := by
        simpa [TransferRow.arg_name, index, hh, hi, Held.sel?, selFitsExcept, he] using fit
      have ok := fun q hq => d.target_fit (List.all_eq_true.mp outside q hq) (List.all_eq_true.mp old q hq)
      simp only [Held.sel?, selFitsExcept, he]
      exact ⟨List.all_eq_true.mpr (fun q hq => (ok q hq).1), List.all_eq_true.mpr (fun q hq => (ok q hq).2)⟩

private theorem selects {h : Held} {ts : List Place}
    (he : d.store.root? (.binding d.act (entryName x)) = some h) (ht : h.targets = some ts) :
    locHolds d.c.tc d.val d.store d.act (.path ⟨.refParam x, []⟩) ts h.base = true := by
  cases h <;> cases ht <;>
    simp [locHolds, locSelects, Sel.matchesCapture, concretize, rootSel, he, Held.base,
      Loc.boundedAt, boundedIn, shapedAlong, Loc.known]


end Handoff

namespace TransferRow

variable [DecidableEq Ty] (d : TransferRow P Ty) {x : String} {t : Ty} {mode : BindMode} {i : Nat}

/-! ## Validity from the binding recorded in the row -/

private theorem trace_note : ∀ (as : List Access) (m : Machine P), (m.noteClaims as).trace = m.trace
  | [], _ => rfl
  | a :: as, m => by
    have ih := trace_note as
    unfold Machine.noteClaims at ih ⊢
    rw [List.foldl_cons, ih]
    split <;> (try split) <;> rfl

private def event (e : RowEvent) : Event := ⟨d.s, e.toEvKind, d.m.originOf d.s, false⟩

private theorem trace_row :
    (d.m.afterRow d.s d.store d.es).trace.toList = d.m.trace.toList ++ d.es.map d.event := by
  rw [Machine.afterRow, trace_note]
  simp only [Machine.emit, d.record, ite_true, Array.toList_append, List.map_map]
  rfl

/-- A fold that takes a fixed value at one index and keeps it thereafter. -/
private theorem last_update {α : Type} {i n : Nat} {f : α → Nat → α} {init v : α} (lt : i < n)
    (atIndex : ∀ a, f a i = v) (later : ∀ k, i < k → f v k = v) :
    (List.range n).foldl f init = v := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases eq : i = n
    · subst n; exact atIndex _
    · rw [ih (by omega)]
      exact later n (by omega)

/-- Locate the row's last binding in the whole history and identify the
only records that can still affect its validity. -/
private theorem last_record {r : Root} {ts : List Place} {base : RefSupport}
    (log : Logged d.es r ts base) :
    ∃ j, d.m.trace.size ≤ j ∧
      (∃ e, (d.m.afterRow d.s d.store d.es).trace[j]? = some e ∧ e.kind = .refBind r ts base) ∧
      lastBind (d.m.afterRow d.s d.store d.es).trace r = some (j, ts, base) ∧
      ∀ k, j < k → ∀ e, (d.m.afterRow d.s d.store d.es).trace[k]? = some e →
        ∃ recd ∈ d.es, e = d.event recd := by
  obtain ⟨pre, post, eq, hn⟩ := log
  let trace := (d.m.afterRow d.s d.store d.es).trace
  let left := d.m.trace.toList ++ pre.map d.event
  let bind := d.event (.refBind r ts base)
  have all : trace.toList = left ++ bind :: post.map d.event := by
    refine d.trace_row.trans ?_
    rw [eq, List.map_append, List.map_cons, ← List.append_assoc]
  have here : trace[left.length]? = some bind := by
    rw [← Array.getElem?_toList, all, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  have after : ∀ k, left.length < k → ∀ e, trace[k]? = some e → ∃ recd ∈ post, e = d.event recd := by
    intro k hk e he
    rw [← Array.getElem?_toList, all, List.getElem?_append_right (by omega),
      show k - left.length = (k - left.length - 1) + 1 by omega, List.getElem?_cons_succ] at he
    obtain ⟨recd, hm, he⟩ := List.mem_map.mp (List.mem_of_getElem? he)
    exact ⟨recd, hm, he.symm⟩
  refine ⟨left.length, ?_, ⟨bind, here, rfl⟩, ?_, ?_⟩
  · simp only [left, List.length_append, Array.length_toList]
    omega
  · change lastBind trace r = _
    unfold lastBind
    refine last_update (Array.getElem?_eq_some_iff.mp here).1 ?_ ?_
    · intro a
      rw [here]
      simp [bind, event, RowEvent.toEvKind]
    · intro k hk
      cases he : trace[k]? with
      | none => rfl
      | some e =>
        obtain ⟨recd, hm, rfl⟩ := after k hk e he
        cases recd with
        | access => rfl
        | refBind q us b =>
          have ne : q ≠ r := by
            rintro rfl
            exact hn us b hm
          simp [event, RowEvent.toEvKind, ne]
  · intro k hk e he
    obtain ⟨recd, hm, h⟩ := after k hk e he
    exact ⟨recd, by rw [eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hm), h⟩

/-- All accesses in the row are to this activation. Even when the range
has no elements its base is outside, so its path survives too. -/
private theorem avoids {u : Access} {v : Option Held} (hu : RowEvent.access u v ∈ d.es)
    {ts : List Place} {base : RefSupport}
    (ho : ts.all (outsideAct d.act) = true)
    (hb : base.places.all (outsideAct d.act) = true)
    {ev : InvEv Place Root} (he : ev = .write u.place ∨ ev = .consume u.place) :
    ts.any (invalidates machineRel ev) = false ∧ base.endedBy ev = false := by
  have localAccess : ∃ y, u.place.root = .binding d.act y := by
    have hm : u ∈ RowEvent.accesses d.es := List.mem_filterMap.mpr ⟨_, hu, rfl⟩
    rcases d.shape hm with ⟨_, j, hj⟩ | ⟨_, y, _, hy⟩
    · exact ⟨_, congrArg Place.root hj⟩
    · exact ⟨_, congrArg Place.root hy⟩
  obtain ⟨y, hy⟩ := localAccess
  have ne : ∀ q, outsideAct d.act q = true → q.root ≠ u.place.root := by
    intro q h eq
    simp [outsideAct, eq, hy] at h
  constructor
  · apply List.any_eq_false.mpr
    intro q hq
    have diff := ne q (List.all_eq_true.mp ho _ hq)
    rcases he with rfl | rfl <;> simp [invalidates, machineRel, Place.covers, diff, Ne.symm diff]
  · have clear : base.places.any (rangePathEnds ev) = false := by
      apply List.any_eq_false.mpr
      intro b h
      have diff := ne b (List.all_eq_true.mp hb b h)
      rcases he with rfl | rfl <;> simp [rangePathEnds, invalidates, rangePathRel, Place.covers, diff, Ne.symm diff]
    rcases he with rfl | rfl <;> exact clear

/-- Even an unchanged parameter gets a binding in this row. Its selection
survives every later event of the row if it is outside this activation, and
so do the key sets it depends on. -/
theorem fresh (hp : (x, t, .ref) ∈ d.c.body.params) {h : Held}
    (hx : d.store.root? (.binding d.act x) = some h)
    {ts : List Place} (ht : h.targets = some ts)
    (outside : ts.all (outsideAct d.act) = true)
    (base : h.support.places.all (outsideAct d.act) = true) :
    ExitFacts.recorded (d.m.afterRow d.s d.store d.es).trace d.m.trace.size
      (.binding d.act x) ts h.support ∧
      refValid (d.m.afterRow d.s d.store d.es).trace (.binding d.act x) = true := by
  obtain ⟨j, lo, eventAt, last, after⟩ := d.last_record (d.logged hp hx ht)
  refine ⟨⟨j, lo, last, eventAt⟩, ?_⟩
  rw [refValid, refValidWith, last]
  apply List.all_eq_true.mpr
  intro k hk
  have lt := of_decide_eq_true (List.mem_filter.mp hk).2
  cases he : (d.m.afterRow d.s d.store d.es).trace[k]? with
  | none => rfl
  | some e =>
    obtain ⟨recd, hm, rfl⟩ := after k lt e he
    cases recd with
    | refBind => rfl
    | access u v =>
      have w := d.avoids hm outside base (ev := .write u.place) (.inl rfl)
      have c := d.avoids hm outside base (ev := .consume u.place) (.inr rfl)
      cases kind : u.kind <;> cases mark : u.updateTarget <;>
        simp [event, RowEvent.toEvKind, invEvOf, kind, mark, w.1, w.2, c.1, c.2]

end TransferRow

namespace Handoff

variable [DecidableEq Ty] (d : Handoff P Ty) {x : String} {t : Ty} {mode : BindMode} {i : Nat}

private theorem agrees : frameAgrees d.c.tc d.val d.store (d.m.afterRow d.s d.store d.es).trace
    d.rt d.c.body d.act [] [] (entryState d.c.body) = true := by
  simp only [frameAgrees, Bool.and_eq_true]
  refine ⟨⟨⟨d.fits, d.owners⟩, ⟨⟨d.rows_apart, d.typed⟩, d.well_formed⟩⟩, List.all_eq_true.mpr ?_⟩
  intro holder hm
  obtain ⟨ty, hp, targets⟩ := entry_holder _ _ hm
  obtain ⟨decl, j, _, hj⟩ := d.toTransferRow.param hp
  obtain ⟨h, old, bound, copy, ok⟩ := d.toTransferRow.reference hj
  obtain ⟨ts, ht⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨fit, existsAll, live⟩ := d.selection hj old ht
  obtain ⟨outside, base⟩ := d.argument_outside old
  rw [ht, Option.getD_some] at outside
  have valid := (d.toTransferRow.fresh hp bound ht outside base).2
  have selects := d.selects copy ht
  simp [targets, bound, ht, selects, existsAll, valid, heldFits, decl, fit, live]


end Handoff

end SelfTransfer

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

omit [Code C P] in
private theorem suspended_same_roots {R : Realized C P Ty} {m : Machine P}
    {xs ys : List (Frame P)} (eq : R.rootTy xs = R.rootTy ys)
    (holes : List Place) (f : Frame P) (rest : List (Frame P)) :
    R.SuspendedAgree m xs holes f rest → R.SuspendedAgree m ys holes f rest := by
  induction rest generalizing holes f with
  | nil => exact fun h => h
  | cons g rest ih =>
    simp only [Realized.SuspendedAgree, Realized.FrameAgreesAt, eq]
    exact fun h => ⟨h.1, h.2.1, h.2.2.1, ih _ _ h.2.2.2⟩

/-- While a transfer binds the parameters, its old state has no live
own-mode binding beyond primitives. This follows from scope closure
because the abstract transfer event leaves that state unchanged. -/
private theorem transfer_live {R : Realized C P Ty} {fn j : Nat} {b : Body Ty}
    {node : Node Ty} {a : AState Ty}
    (hc : accepted R.tc R.pr R.prog = true) (hf : programFormed R.tc R.pr R.prog = true)
    (hb : R.prog[fn]? = some b) (hn : b.nodes[j]? = some node) (ha : R.stateAt fn j = some a)
    (he : node.evs = [.transfer fn b.params.length]) :
    ∀ x ∈ a.live, ∀ t, b.decl? x = some (t, .own) → R.tc.primitive t = true := by
  obtain ⟨hj, _⟩ := List.getElem?_eq_some_iff.mp hn
  obtain ⟨hfn, _⟩ := List.getElem?_eq_some_iff.mp hb
  obtain ⟨extra, pass⟩ := Joins.final_pass hc hf hb
  have recd := pass.atNode hj
  have hi := Realized.ins_of_stateAt hb ha
  rw [recd.before] at hi
  have ho := recd.after
  simp only [Joins.output, hn, Option.getD_some, he, passEvents, List.foldl_cons, List.foldl_nil,
    evStep, Option.some.inj (Option.some.inj hi)] at ho
  simp only [programFormed, Bool.and_eq_true] at hf
  have h := List.all_eq_true.mp hf.1.1.2 fn (List.mem_range.mpr hfn)
  simp only [hb, List.all_eq_true, List.mem_range] at h
  have tx := h j hj
  simp only [hn, ho, Option.bind_some, id, Node.transfers, he, List.any_cons, Ev.isTransfer,
    Bool.true_or, Bool.not_true, Bool.false_or, Bool.and_eq_true] at tx
  intro x hx t hdecl
  simpa [hdecl] using List.all_eq_true.mp tx.2 x hx

end

/-- `GotoStepAgrees` for one sequential program: the
step to the next node of this function, including a self transfer to its
entry [FN-10]. Both paths retain the waiting frames. The run's one strand
(`reached_shape`) is what the proof reads, so of a program that is not sequential the statement stays open. -/
theorem gotoStepAgrees_of_obligations
    (row : RowEventsAgreeShared) (edge : EdgeKeepsAgreement) (waiting : SuspendedFramesAgree)
    {C P Ty : Type} [Code C P] [DecidableEq Ty] (R : Realized C P Ty) (hseq : R.prog.sequential = true)
    (m m' : Machine P) (s : StrandId) (st : Strand P) (f : Frame P) (callers : List (Frame P))
    (store : Store) (evs : List RowEvent) (n : P) :
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.goto n) → R.AllAgree m' := by
  intro hfrom hp hm hfr hres
  obtain ⟨hs, ht, hr, hnew, only⟩ := goto_after hseq hfrom hp hm hfr hres
  have real := hfrom.1.1
  have reach := hfrom.1.2.2.1
  have step := hfrom.2.2.2.1
  have hst := hfrom.2.2.1
  have hag := hfrom.2.1
  obtain ⟨_, _, hss⟩ := stepBy_next step
  have hend := (stepStrand_next_shape hss).1
  have run : RunningFrame R.code R.env m s st f := ⟨reach, hend, hst, hp, hm, callers, hfr⟩
  have stack := hag.2 hend s st hst
  rw [hp] at stack
  have both : R.FrameAgreesAt m st.frames f [] [] ∧ R.SuspendedAgree m st.frames [] f callers := by
    rw [hfr] at stack ⊢
    exact stack
  have hw := waiting C P Ty R m s st f callers store evs (.goto n) hfrom.1 run hfr both.1 both.2 hfrom.2.2.2.2.2 hres
  obtain ⟨fn, j, b, a, hj, hb, ha, before⟩ := both.1
  obtain ⟨g, i, hg, hz⟩ := realizes_at real run
  rw [hj] at hg
  obtain ⟨eg, ei⟩ := Prod.mk.inj (Option.some.inj hg)
  subst g i
  have res := hres
  unfold Realized.result at res
  rw [res] at hz
  obtain ⟨c, input, node, hat, acts, leaves⟩ := stepRealizes_ok hz
  have formed := nodeFormed_of_programFormed real.2.1 hat
  obtain ⟨b', hb', hi, hn, rfl⟩ := nodeAt?_some hat
  rw [hb] at hb'
  cases hb'
  rw [Realized.ins_of_stateAt hb ha] at hi
  cases hi
  have single := SelfTransfer.singleton real.2.2.2.1 hb hn formed
  have checked := acts
  simp only [stepActs, Bool.and_eq_true] at acts
  obtain ⟨k, hk, kind⟩ := SelfTransfer.target (tc := R.tc) (pr := R.pr fn) hn acts.2 single
  refine ⟨hr.trans hag.1, ?_⟩
  intro hend' t x hx
  have reaches := (stepFrom_reaches hseq hfrom).1
  let f' := { f with point := n }
  let st' := { st with steps := st.steps + 1, frames := f' :: callers }
  have run' : RunningFrame R.code R.env m' s st' f' :=
    ⟨reaches, hend', hnew, hp, hm, callers, rfl⟩
  obtain ⟨fn', k', body, a', nd, hn', hbody, ha', hnd⟩ := stateAt_running real run'
  change R.nodeOf n = _ at hn'
  rw [hk] at hn'
  obtain ⟨ef, ek⟩ := Prod.mk.inj (Option.some.inj hn')
  subst fn' k'
  rw [hb] at hbody
  cases hbody
  have rt : R.rootTy st'.frames = R.rootTy st.frames := by
    rw [hfr]
    exact stackRootTy_point hj hk
  have carried : CapturesCarried R.tc (reboundAt b k) a' (R.val m f) (R.val m' f') store f.act := by
    have hc := (capturesKept_of_realizes real m m' s s s st st' f f' reach step hst
      (by rw [hfr]; exact List.mem_cons_self) hnew rfl).1 callers rfl fn k b a' hk hb
      (Realized.ins_of_stateAt hb ha')
    rw [hs] at hc
    exact hc.1
  have runAgrees : frameAgrees R.tc (R.val m' f') store (m.afterRow s store evs).trace
      (R.rootTy st.frames store) b f.act [] [] a' = true := by
    rcases kind with ⟨ordinary, he⟩ | ⟨transfers, rfl⟩
    · obtain ⟨_, pass⟩ := Joins.final_pass real.1 real.2.1 hb
      obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hn
      have ho := Realized.outAt_of (R := R) hb (pass.atNode lt).after
      exact edge C P Ty R fn j k b node _ a' _ _ _ _ _ _ [] [] real.1 real.2.1 hb hn he ho ha' carried
        (row C P Ty R m s st f fn j b node a _ store evs (.goto n) hfrom.1 run hj hb hn ordinary
          ha ho before (Realized.shares_of_running hfrom.2.2.2.2.1 run hj hb ha) hfrom.2.2.2.2.2 hres)
    · have he := single transfers
      have live := transfer_live (R := R) real.1 real.2.1 hb hn ha he
      have fit := (stepLeaves_parts leaves).fitsAfter
      rw [he] at fit
      have wf := real.2.1
      simp only [programFormed, Bool.and_eq_true] at wf
      have roots := (reached_noRedirect_roots hseq real reaches).2
      rw [hs] at roots
      obtain ⟨ne, _⟩ := List.getElem?_eq_some_iff.mp hnd
      have enter := Joins.entry_transfer ne (Realized.ins_of_stateAt hb ha')
      apply enter.agrees (Joins.entry_good (allow := fun _ => True) b (fun _ => trivial)) carried
      rw [Realized.rootTy_store hseq st.frames store m.store]
      refine SelfTransfer.Handoff.agrees (P := P) (Ty := Ty) {
        toTransferRow := SelfTransfer.TransferRow.ofStep R s j real hag.1 hb transfers he hres checked leaves
        rt := R.rootTy st.frames m.store, roots, cells := ?_, rows := ?_, oldLive := live, before, fit }
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, cells⟩ := real
        exact cells
      · intro e hmemb
        have hrow := List.all_eq_true.mp wf.2.1 b (List.mem_of_getElem? hb)
        obtain ⟨⟨x, ty, mode⟩, mem, eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hrow e hmemb)
        simp only [Bool.and_eq_true, beq_iff_eq] at eq
        exact ⟨ty, by rw [← eq.1, ← eq.2]; exact mem⟩
  rw [only t x hx]
  change R.StackAgrees m' (pendingPlaces st.pending) st'.frames
  rw [hp]
  change R.FrameAgreesAt m' st'.frames f' [] [] ∧ R.SuspendedAgree m' st'.frames [] f' callers
  constructor
  · refine ⟨fn, k, b, a', hk, hb, ha', ?_⟩
    rw [hs, ht, rt]
    exact runAgrees
  · apply (suspendedAgree_after real reach step hst hfr hnew (f' := f') rfl st'.frames [] ).mp
    apply (suspendedAgree_point (R := R.valuedAt m) (m := m') (frames := st'.frames)
      (f := f) (n := n) hj hk [] callers).mpr
    apply suspended_same_roots (R := R.valuedAt m) (xs := st.frames) (ys := st'.frames) rt.symm
    have hw' := (Realized.suspendedAgree_valuedAt (R := R.valuedAt m) (m := m)
      (x := m.afterRow s store evs) (y := m') (frames := st.frames)
      (hs.trans (Machine.afterRow_store m s store evs).symm) ht [] f callers (fun _ _ => rfl)).mp
    exact hw' hw

end Kernel
