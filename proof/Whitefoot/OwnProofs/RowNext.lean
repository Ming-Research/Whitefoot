import Whitefoot.OwnProofs.Interface
import Whitefoot.OwnProofs.Store
import Whitefoot.OwnProofs.NodeAcceptance
import Whitefoot.OwnProofs.RowSteps
import Whitefoot.OwnProofs.Joins
import Whitefoot.OwnProofs.Consequences
import Whitefoot.RelProofs

/-!
# Part L4, block D, part 3: steps within a function and data shared with creation

Lemmas both block D's proof of `GotoStepAgrees` and its proof of
`CreateStepAgrees` read: the machine a realized row step leaves, in terms of
the machine just after its row (`Machine.afterRow`), after a step that goes
on at a node (`goto_machine`) and after a creation (`create_machine`,
`create_ok_store`), with its store, trace, record and one strand
(`strands_after`, `goto_after`, `create_after`); that no strand of a realized run
redirects a place, so a creation's handle lands on the binding its node names
(`reached_noRedirect`, `Strand.reached_nil`); the analysis's state at a
running frame's node (`stateAt_running`); that the declared types of a
stack's roots, a waiting frame's hold on what the frame above writes and the
waiting frames' agreement do not change when the running frame moves within
its function (`stackRootTy_point`, `waitsHeldAt_point`,
`suspendedAgree_point`); and the valuations of the running and the waiting
frames across the step (`frameAgreesAt_of_valued`, `suspendedAgree_after`).

The transfer to node zero needs every populated root to exist. The same
induction that rules out redirection proves this property of the store.
-/

namespace Kernel

section
variable {P : Type}

/-- Appending events to the trace changes no store. -/
theorem Machine.emit_store (m : Machine P) (s : StrandId) (ks : List EvKind) :
    (m.emit s ks).store = m.store := by
  unfold Machine.emit
  split <;> rfl

/-- Appending events to the trace keeps whether the machine records them. -/
theorem Machine.emit_record (m : Machine P) (s : StrandId) (ks : List EvKind) :
    (m.emit s ks).record = m.record := by
  unfold Machine.emit
  split <;> rfl

/-- Counting the claims of one-word cells changes no store. -/
theorem Machine.noteClaims_store : ∀ (accs : List Access) (m : Machine P),
    (m.noteClaims accs).store = m.store
  | [], _ => rfl
  | a :: as, m => by
    have ih := Machine.noteClaims_store as
    unfold Machine.noteClaims at ih ⊢
    rw [List.foldl_cons, ih]
    split <;> (try split) <;> rfl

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
        | (cases h; exact hset _ _ rfl hst)
    | cons g rest =>
      simp only [applyControl] at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h; refine hset _ _ ?_ hst; rw [lifecycleWrite_strands (by assumption)]
           (try simp [Machine.emit_strands]); done)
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
      | (cases h; simp only [Machine.setStrand, Machine.emit_store]; exact hs.drop _)
      | (rename_i hw; cases h; apply RootsExist.lifecycle _ hw
         simp only [Machine.emit_store]; exact hs.drop _)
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

/-- No strand of a machine a realized run reaches redirects a place: the run
starts with one strand that redirects nothing, a step it owes keeps that, and
a realized row step ends with a control that goes on at points of nodes
(`controlMatches_goesOn`), which starts no member of an overlap site. -/
theorem reached_noRedirect_roots {C P : Type} [Code C P] {c : C} {env : Env} {tc : TypeCells Ty}
    {pr : Nat → Nat → Query Ty → Bool} {prog : Program Ty} {nodeOf : P → Option (Nat × Nat)}
    {val : Machine P → Frame P → Valuation} (hreal : RealizesProgram c env tc pr prog nodeOf val)
    {m : Machine P} (hr : Reaches c env (Machine.start c) m) : NoRedirect m ∧ RootsExist m.store := by
  refine reaches_invariant (fun u => NoRedirect u ∧ RootsExist u.store) ?_ ?_ hr
  · refine ⟨?_, by simp [RootsExist, Machine.start]⟩
    intro x hx
    simp only [Machine.start, List.mem_singleton] at hx
    subst hx
    rfl
  · rintro m m' s hrm ⟨hnr, roots⟩ hstep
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
      obtain ⟨x, hsts, hxm, _⟩ := reached_shape hreal hrm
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
          have hgo := controlMatches_goesOn hacts.2
          simp only [hfr, hex] at hss
          refine ⟨noRedirect_applyControl hss ?_ hst hgo, RootsExist.control ?_ hgo hss⟩
          · exact NoRedirect.of_strands (by simp only [Machine.noteClaims_strands, Machine.emit_strands]) hnr
          · simp only [Machine.noteClaims_store, Machine.emit_store]
            exact roots.row hex

theorem reached_noRedirect {C P : Type} [Code C P] {c : C} {env : Env} {tc : TypeCells Ty}
    {pr : Nat → Nat → Query Ty → Bool} {prog : Program Ty} {nodeOf : P → Option (Nat × Nat)}
    {val : Machine P → Frame P → Valuation} (hreal : RealizesProgram c env tc pr prog nodeOf val)
    {m : Machine P} (hr : Reaches c env (Machine.start c) m) : NoRedirect m :=
  (reached_noRedirect_roots hreal hr).1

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

/-- The strand a step of a realized run starts from is the machine's one
strand, of the step's identity. -/
theorem stepFrom_strands {R : Realized C P Ty} {m m' : Machine P} {s : StrandId} {st : Strand P}
    (hfrom : R.StepFrom m s st m') : m.strands = [st] ∧ st.id = s := by
  unfold Realized.StepFrom Realized.Reached at hfrom
  obtain ⟨⟨hreal, _, hreach, _⟩, _, hs, _⟩ := hfrom
  obtain ⟨x, hsts, _, _⟩ := reached_shape hreal hreach
  refine ⟨?_, strand?_id hs⟩
  rw [hsts, RunShape.strand_eq hsts hs]

/-- The machine a step of a realized run reaches is one the run reaches, and
every strand of it redirects no place. -/
theorem stepFrom_reaches {R : Realized C P Ty} {m m' : Machine P} {s : StrandId} {st : Strand P}
    (hfrom : R.StepFrom m s st m') : Reaches R.code R.env (Machine.start R.code) m' ∧ NoRedirect m := by
  unfold Realized.StepFrom Realized.Reached at hfrom
  obtain ⟨⟨hreal, _, hreach, _⟩, _, _, hstep⟩ := hfrom
  exact ⟨hreach.tail hstep, reached_noRedirect hreal hreach⟩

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
  have hid := (stepFrom_strands hfrom).2
  unfold Realized.StepFrom at hfrom
  obtain ⟨_, _, hs, hstep⟩ := hfrom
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
    {e : List Effect} (hfrom : R.StepFrom m s st m') (hm' : m' = commit (M.setStrand z) e)
    (hM : M.strands = m.strands) (hid : z.id = st.id) :
    m'.strands = [z] ∧ m'.strand? s = some z ∧ (∀ t x, m'.strand? t = some x → x = z) := by
  obtain ⟨hsts, hs⟩ := stepFrom_strands hfrom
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
    (hfrom : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hfr : st.frames = f :: callers) (hres : R.result m st f = .ok store evs (.goto n)) :
    m'.store = store ∧ m'.trace = (m.afterRow s store evs).trace ∧ m'.record = m.record ∧
      m'.strand? s = some { st with steps := st.steps + 1, frames := { f with point := n } :: callers } ∧
      (∀ t x, m'.strand? t = some x →
        x = { st with steps := st.steps + 1, frames := { f with point := n } :: callers }) := by
  obtain ⟨e, he⟩ := goto_machine hfrom hp hm hfr hres
  obtain ⟨_, h₁, h₂⟩ := strands_after hfrom he (Machine.afterRow_strands m s store evs) rfl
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
    (hfrom : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hfr : st.frames = f :: callers) (hres : R.result m st f = .ok store evs (.create .shared w v d n)) :
    (store.setRoot (.state (f.origin, (m.counts f.origin).creations)) (some (.owned v))).put d
        (some (.owned (.handle (f.origin, (m.counts f.origin).creations)))) = some m'.store ∧
      m'.record = m.record ∧
      m'.strand? s = some { st with steps := st.steps + 1, frames := { f with point := n } :: callers } ∧
      (∀ t x, m'.strand? t = some x →
        x = { st with steps := st.steps + 1, frames := { f with point := n } :: callers }) := by
  obtain ⟨mc, e, hmc, he⟩ := create_machine hfrom hp hm hfr hres
  have hst : st.redirect = [] := (stepFrom_reaches hfrom).2 st (by rw [(stepFrom_strands hfrom).1]; simp)
  have hM : ((mc.setCounts f.origin { (m.afterRow s store evs).counts f.origin with
      creations := ((m.afterRow s store evs).counts f.origin).creations + 1 }).strands) = m.strands := by
    show mc.strands = m.strands
    rw [create_strands hmc, Machine.afterRow_strands]
  obtain ⟨_, h₁, h₂⟩ := strands_after hfrom he hM rfl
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
  unfold stepRealizes at hrz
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
theorem stackRootTy_point {P : Type} {prog : Program Ty} {nodeOf : P → Option (Nat × Nat)} {f : Frame P}
    {n : P} {callers : List (Frame P)} {fn j k : Nat} (hj : nodeOf f.point = some (fn, j))
    (hk : nodeOf n = some (fn, k)) :
    stackRootTy prog nodeOf ({ f with point := n } :: callers) = stackRootTy prog nodeOf (f :: callers) := by
  funext r
  cases r with
  | binding a x =>
    unfold stackRootTy
    cases ha : f.act == a with
    | true => simp [List.find?, ha, hj, hk]
    | false => simp [List.find?, ha]
  | _ => rfl

section
variable {C P : Type} [Code C P]

omit [Code C P] in
/-- A waiting frame holds what the frame above it may write alike when the
frame above moves to another node of its function: the clause reads only the
frame above's function and activation (`waitsHeld`). -/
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
/-- The frames that wait agree alike when the running frame above them moves
to another node of its function. -/
theorem suspendedAgree_point {R : Realized C P Ty} {m : Machine P} {frames : List (Frame P)} {f : Frame P}
    {n : P} {fn j k : Nat} (hj : R.nodeOf f.point = some (fn, j)) (hk : R.nodeOf n = some (fn, k))
    (holes : List Place) (callers : List (Frame P)) :
    R.SuspendedAgree m frames holes { f with point := n } callers ↔ R.SuspendedAgree m frames holes f callers := by
  cases callers with
  | nil => simp [Realized.SuspendedAgree]
  | cons g rest => simp only [Realized.SuspendedAgree, waitsHeldAt_point hj hk]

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
    (h : frameAgrees R.tc (R.val m f) m'.store m'.trace (R.rootTy frames) b f'.act holes releasing a = true) :
    R.FrameAgreesAt m' frames f' holes releasing := by
  refine ⟨fn, j, b, a, hn, hb, ha, ?_⟩
  rw [frameAgrees_of_capturesKept hreal hreach hstep hst (by rw [hfr]; exact List.mem_cons_self) hst' hfr' hact
    hn hb ha]
  exact h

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
    (by rw [hfr]; exact List.mem_cons_of_mem _ hg) hst' rfl).2 f' callers hfr' hg

end

end

/-! ## A goto and the state it reaches -/

namespace SelfTransfer

/-- The facts at the handoff after the scopes have ended. The running
frame still agrees with the old state. Its parameters are bound anew by
the row, whose accesses are judged against that old state. -/
structure Handoff (P Ty : Type) [DecidableEq Ty] where
  c : Ctx Ty
  fn : Nat
  a : AState Ty
  val : Valuation
  rt : Root → Option Ty
  m : Machine P
  s : StrandId
  act : ActId
  store : Store
  es : List RowEvent
  reach : StrandReach
  row : Row P
  next : P
  record : m.record = true
  roots : RootsExist store
  cells : LawfulCells c.tc
  distinct : c.body.boundNames.Nodup
  names : ∀ x t mode, (x, t, mode) ∈ c.body.params → machineName x = false
  rows : ∀ e ∈ c.body.row, ∃ t, (e.path.param, t, .ref) ∈ c.body.params
  oldLive : ∀ x ∈ a.live, ∀ t, c.body.decl? x = some (t, .own) → c.tc.primitive t = true
  before : frameAgrees c.tc val m.store m.trace rt c.body act [] [] a = true
  run : execRow reach row m.store [] = .ok store es (.goto next)
  matchesRow : accessesMatch c.tc val m.store act none (RowEvent.accesses es)
    (evAccesses c a 0 (.transfer fn c.body.params.length)) = true
  binds : ∀ x t, (x, t, .ref) ∈ c.body.params → ∀ u v, RowEvent.access u v ∈ es →
    u.place = Place.binding act x → u.claim = false
  entry : entryHeld c store act [.transfer fn c.body.params.length] = true
  passed : transferLeaves c m.store store act [.transfer fn c.body.params.length] = true
  fit : fitsIn c.tc store c.body act [] a = true

variable {P Ty : Type} [DecidableEq Ty]

/-- The transfer event is alone in its node. Its callee and arity are
fixed by the typed call, even when its body has no parameters. -/
theorem singleton {tc : TypeCells Ty} {prog : Program Ty} {fn : Nat} {b : Body Ty}
    {j : Nat} {node : Node Ty} {c : Ctx Ty} {a : AState Ty}
    (ht : callsTyped tc prog = true) (hb : prog[fn]? = some b) (hn : b.nodes[j]? = some node)
    (hf : nodeFormed c a node.evs = true) (htn : node.transfers = true) :
    node.evs = [.transfer fn b.params.length] := by
  obtain ⟨hfn, _⟩ := List.getElem?_eq_some_iff.mp hb
  have hc := List.all_eq_true.mp ht fn (List.mem_range.mpr hfn)
  simp only [hb] at hc
  have he := List.all_eq_true.mp hc node (List.mem_of_getElem? hn)
  unfold Node.transfers at htn
  simp only [nodeFormed, Bool.and_eq_true, htn, Bool.not_true, Bool.false_or, beq_iff_eq] at hf
  obtain ⟨ev, hm, hi⟩ := List.any_eq_true.mp htn
  have hty := List.all_eq_true.mp he ev hm
  cases ev <;> try cases hi
  case transfer f n =>
    simp only [evTyped, Bool.and_eq_true, beq_iff_eq] at hty
    rw [hty.1, hty.2] at hm
    obtain ⟨e, eq⟩ := List.length_eq_one_iff.mp hf.1.1.2
    rw [eq] at hm ⊢
    rw [← List.mem_singleton.mp hm]

/-- An ordinary goto follows a graph edge. A self transfer restarts
at zero, independently of the node's list of successors. -/
theorem target {tc : TypeCells Ty} {prog : Program Ty} {fn j : Nat} {b : Body Ty}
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
    exact ⟨0, by simpa using h, .inr ⟨ht, rfl⟩⟩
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
        · simpa [hp, ctxAt, hn] using h
      exact ⟨k, by simp [hh.1], .inl ⟨ht, hh.2⟩⟩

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
    exact fun h => ⟨h.1, h.2.1, ih _ _ h.2.2⟩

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

/-- Assemble the running frame and the suspended stack, leaving only
the agreement of the freshly bound parameters to the transfer proof. -/
private theorem goto_of_entry
    (entry : ∀ (P Ty : Type) [DecidableEq Ty] (d : SelfTransfer.Handoff P Ty),
      frameAgrees d.c.tc d.val d.store (d.m.afterRow d.s d.store d.es).trace d.rt d.c.body d.act [] []
        (entryState d.c.body) = true)
    (row : RowEventsAgree) (edge : EdgeKeepsAgreement) (waiting : SuspendedFramesAgree) :
    GotoStepAgrees := by
  intro C P Ty code dec R m m' s st f callers store evs n hfrom hp hm hfr hres
  obtain ⟨hs, ht, hr, hnew, only⟩ := goto_after hfrom hp hm hfr hres
  have real := hfrom.1.1
  have reach := hfrom.1.2.2.1
  have step := hfrom.2.2.2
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
  have hw := waiting C P Ty R m s st f callers store evs (.goto n) hfrom.1 run hfr both.1 both.2 hres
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
  simp only [stepActs, Bool.and_eq_true] at acts
  obtain ⟨k, hk, kind⟩ := SelfTransfer.target (tc := R.tc) (pr := R.pr fn) hn acts.2 single
  refine ⟨hr.trans hag.1, ?_⟩
  intro hend' t x hx
  have reaches := (stepFrom_reaches hfrom).1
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
  have runAgrees : frameAgrees R.tc (R.val m f) store (m.afterRow s store evs).trace
      (R.rootTy st.frames) b f.act [] [] a' = true := by
    rcases kind with ⟨ordinary, he⟩ | ⟨transfers, rfl⟩
    · obtain ⟨_, pass⟩ := Joins.final_pass real.1 real.2.1 hb
      obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hn
      have ho := Realized.outAt_of (R := R) hb (pass.atNode lt).after
      exact edge C P Ty R fn j k b node _ a' _ _ _ _ _ [] [] real.1 real.2.1 hb hn he ho ha'
        (row C P Ty R m s st f fn j b node a _ store evs (.goto n) hfrom.1 run hj hb hn ordinary
          ha ho before hres)
    · have he := single transfers
      have live := transfer_live (R := R) real.1 real.2.1 hb hn ha he
      obtain ⟨_, _, _, en, tr, fit, _, _⟩ := stepLeaves_parts leaves
      rw [he] at en tr fit
      have ac := acts.1.2
      rw [he] at ac
      have names : namesFormed R.prog = true := real.2.2.2.2.2.2.2.2.1
      have wf := real.2.1
      simp only [programFormed, Bool.and_eq_true] at wf
      have namesB := List.all_eq_true.mp names b (List.mem_of_getElem? hb)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at namesB
      have roots := (reached_noRedirect_roots real reaches).2
      rw [hs] at roots
      obtain ⟨ne, _⟩ := List.getElem?_eq_some_iff.mp hnd
      have enter := Joins.entry_transfer ne (Realized.ins_of_stateAt hb ha')
      apply enter.agrees (Joins.entry_good b)
      refine entry P Ty { c := ctxAt R.tc (R.pr fn) b j, fn, a, val := R.val m f,
        rt := R.rootTy st.frames, m, s, act := f.act, store, es := evs, reach := st.reach,
        row := Code.rowAt R.code f.point f.act, next := n, record := hag.1, roots,
        cells := ?_, distinct := namesB.1, names := ?_, rows := ?_, oldLive := live, before,
        run := res, matchesRow := ?_, binds := ?_, entry := en, passed := tr, fit := fit }
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, cells⟩ := real
        exact cells
      · intro x ty mode hmem
        have hh := List.all_eq_true.mp namesB.2 x
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr
            ⟨(x, ty, mode), List.mem_append_left _ hmem, rfl⟩)))
        simpa using hh
      · intro e hmemb
        have hrow := List.all_eq_true.mp wf.2 b (List.mem_of_getElem? hb)
        obtain ⟨⟨x, ty, mode⟩, mem, eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hrow e hmemb)
        simp only [Bool.and_eq_true, beq_iff_eq] at eq
        exact ⟨ty, by rw [← eq.1, ← eq.2]; exact mem⟩
      · simpa only [nodeAccesses, nodeAccessesFrom, List.append_nil] using ac
      · intro x ty hparam u v hmem hu
        have hc := List.all_eq_true.mp acts.1.1 (.access u v) hmem
        have hit : (b.params.any fun (y, _, mode) => mode == .ref && u.place == Place.binding f.act y) = true :=
          List.any_eq_true.mpr ⟨(x, ty, .ref), hparam, by simp [hu]⟩
        simpa [transfers, hit] using hc
  rw [only t x hx]
  change R.StackAgrees m' (pendingPlaces st.pending) st'.frames
  rw [hp]
  change R.FrameAgreesAt m' st'.frames f' [] [] ∧ R.SuspendedAgree m' st'.frames [] f' callers
  constructor
  · refine frameAgreesAt_of_valued real reach step hst hfr hnew (callers := callers)
      (f' := f') (rest := callers) rfl rfl hk hb ha' ?_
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
