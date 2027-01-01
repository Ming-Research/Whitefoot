module

public import Whitefoot.DescribeProof.ClauseReads.RootsExit
public import Whitefoot.DescribeProof.Forms.Binding
public import Whitefoot.DescribeProof.Forms.HeldSlots

/-!
# Where a reference that a row binds last points (part L8, #2122)

A statement may take a value out of a binding, use it as an offset, and store
the reference it forms. The reference must have nothing in the emptied
binding, since that binding leaves scope next. Its binding record belongs to
an event of chapter 7's body, which holds it valid once it is formed
(`bound_valid`). What a valid holder selects or depends on is rooted at live
bindings, and those hold values at the event's boundary
(`RootsLive.boundary_live`). So an emptied binding is none of them
(`spent_by_write`).
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof OtherSteps

/-! ## The holder a binding event leaves -/

section Holder

variable {Ty : Type} [DecidableEq Ty] {c : Ctx Ty} {st : AState Ty} {e : Ev Ty} {x : String}

/-- An event that chapter 7 does not reject leaves a valid holder of each name
it binds. -/
theorem bound_valid (clean : (evStep c st e).2 = []) (mem : x ∈ e.boundRefs) :
    ∃ g ∈ (evStep c st e).1.holders, g.name = x ∧ g.invalid = none := by
  have fresh : ∀ (a : AState Ty) (r : String) (ls : List (Loc Ty)) (subjects : RefSubjects Ty) (range : Bool)
      (deps : List (SelectionDep Ty)),
      ∃ g ∈ (a.bindRef r ls subjects range deps).holders, g.name = r ∧ g.invalid = none :=
    fun _ _ _ _ _ _ => ⟨_, List.mem_append_right _ (List.mem_singleton.2 rfl), rfl, rfl⟩
  have formed : ∀ (r : String) (p : RPlace Ty), (formRef c st r p).2 = [] →
      ∃ g ∈ (formRef c st r p).1.holders, g.name = r ∧ g.invalid = none := by
    intro r p clean
    cases h : formationRejection c st p with
    | some _ => simp [formRef, h] at clean
    | none =>
      simp only [formRef, h]
      exact fresh _ _ _ _ _ _
  cases e with
  | formRef r p =>
    rw [show x = r from List.mem_singleton.1 mem]
    exact formed r p clean
  | formRange r b lo hi =>
    rw [show x = r from List.mem_singleton.1 mem]
    cases h : c.body.placeTy c.tc b with
    | none => simp [evStep, formRange, h] at clean
    | some t =>
      have eq : evStep c st (.formRange r b lo hi) = formRef c st r (b.extend [.range t lo hi]) := by
        simp only [evStep, formRange, h]
      rw [eq] at clean ⊢
      exact formed r _ clean
  | formEntries r m keys i =>
    rw [show x = r from List.mem_singleton.1 mem]
    cases first : formationRejection c st m with
    | some _ => simp [evStep, first] at clean
    | none =>
      cases second : formationRejection c st keys with
      | some _ => simp [evStep, first, second] at clean
      | none =>
        simp only [evStep, first, second]
        exact fresh _ _ _ _ _ _
  | selectRef p v bs =>
    cases h : accessRejection c st p with
    | some _ => simp [evStep, h] at clean
    | none =>
      simp only [evStep, h]
      have folded : ∀ (bs : List (String × Nat)) (a : AState Ty),
          (x ∈ bs.map (·.1) ∨ ∃ g ∈ a.holders, g.name = x ∧ g.invalid = none) →
          ∃ g ∈ (bs.foldl (fun s (z : String × Nat) => s.bindRef z.1
            ((resolve st p).map (·.extend [.payload v z.2])) { places := lengthSubjects st (p.extend [.payload v z.2]) }
            false (dependenciesOf st (p.extend [.payload v z.2]))) a).holders, g.name = x ∧ g.invalid = none := by
        intro bs
        induction bs with
        | nil =>
          intro a given
          rcases given with mem | given
          · cases mem
          · exact given
        | cons z bs ih =>
          intro a given
          rw [List.foldl_cons]
          apply ih
          by_cases same : z.1 = x
          · right
            rw [← same]
            exact fresh _ _ _ _ _ _
          · rcases given with mem | ⟨g, mem, name, valid⟩
            · rcases List.mem_cons.1 mem with eq | mem
              · exact absurd eq.symm same
              · exact .inl mem
            · refine .inr ⟨g, List.mem_append_left _ (List.mem_filter.2 ⟨mem, ?_⟩), name, valid⟩
              show (g.name != z.1) = true
              rw [name]
              simpa using Ne.symm same
      exact folded bs st (.inl mem)
  | _ => exact absurd mem List.not_mem_nil

end Holder

/-! ## The binding records of a completed row -/

section Rows

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- Each binding record of a node that begins no atomic statement is a source
event's, which leaves a valid holder of the name. -/
theorem bound_source (d : RowDone C P Ty) (x : RowAccess d.toRowRun) {r : Root} {ts : List Place}
    {support : RefSupport} (record : RowEvent.refBind r ts support ∈ x.added)
    (noBegin : ∀ e ∈ d.node.evs, ∀ n p guard, e ≠ .atomicBegin n p guard) :
    ∃ pre e post i name, d.node.evs = pre ++ e :: post ∧ e.boundRefs[i]? = some name ∧
      r = .binding d.f.act name ∧ x.sourceAt pre e i name ts support ∧
      ∃ g ∈ (d.captures (pre ++ [e])).input.holders, g.name = name ∧ g.invalid = none := by
  rcases d.toRowRun.source_records.2 x _ _ _ record with atomic | ⟨pre, e, post, i, name, split, slot, eq, source⟩
  · obtain ⟨_, _, last, begun, _⟩ := atomicBindMatches_root atomic
    obtain ⟨_, _, _, _, rfl, _⟩ := Ev.begin_of_begun begun
    exact (noBegin _ (Ev.mem_of_getLast? last) _ _ _ rfl).elim
  · refine ⟨pre, e, post, i, name, split, slot, eq, source, ?_⟩
    have state : (d.captures (pre ++ [e])).input = (evStep d.context (d.captures pre).input e).1 :=
      RowShares.input_append d.toRowRun pre [e]
    rw [state]
    exact bound_valid (RowBinding.event_clean (d := d.toRowContext.toInput) split) (List.mem_of_getElem? slot)

/-- So the name is one the program declares. -/
theorem bound_user (d : RowDone C P Ty) (x : RowAccess d.toRowRun) {r : Root} {ts : List Place}
    {support : RefSupport} (record : RowEvent.refBind r ts support ∈ x.added)
    (noBegin : ∀ e ∈ d.node.evs, ∀ n p guard, e ≠ .atomicBegin n p guard) :
    ∃ name, r = .binding d.f.act name ∧ machineName name = false := by
  obtain ⟨pre, e, post, _, name, split, _, eq, _, g, mem, same, _⟩ := bound_source d x record noBegin
  refine ⟨name, eq, ?_⟩
  rw [← same]
  exact d.toRowRun.prefix_user (pre := pre ++ [e]) ⟨post, by simp [split]⟩ mem

/-- Where the last access of a row binds a reference, each binding of the
activation it selects or depends on holds a value. -/
theorem bound_owned (d : RowDone C P Ty) (x : RowAccess d.toRowRun) {ctl : Control P} (last : x.next = .finish ctl)
    (holes : d.ctl.pendingDest = []) {r : Root} {ts : List Place} {held : Held}
    (record : RowEvent.refBind r ts held.support ∈ x.added)
    (noBegin : ∀ e ∈ d.node.evs, ∀ n p guard, e ≠ .atomicBegin n p guard)
    (root : d.store.root? r = some held) (targets : held.targets = some ts) {y : String} {q : Place}
    (mem : q ∈ ts ∨ q ∈ held.support.places) (at_ : q.root = .binding d.f.act y) :
    ∃ v, d.store.root? (.binding d.f.act y) = some (.owned v) := by
  obtain ⟨pre, e, post, i, name, split, slot, rfl, source, g, there, rfl, valid⟩ := bound_source d x record noBegin
  have rest := x.rest
  rw [last, execRow] at rest
  injection rest with _ same _
  obtain ⟨lower, index, _⟩ := RowAccess.sourceAt_parts source
  have inside := (List.getElem?_eq_some_iff.1 slot).1
  have limit := RowShares.accesses_le d.toRowRun (pre ++ [e]) post
  rw [show pre ++ [e] ++ post = d.node.evs by simp [split], (d.toRowRun.capturePositions d.node.evs).2.1,
    ← d.toRowRun.access_count] at limit
  have all : (RowEvent.accesses d.events).length = (RowEvent.accesses x.prior).length + 1 := by
    rw [← same, RowEvent.accesses_append, List.length_append, x.advance.one_access]
    rfl
  have count : (RowEvent.accesses d.events).length = (d.captures (pre ++ [e])).accesses := by
    omega
  have cut : d.boundary (pre ++ [e]) d.store d.events :=
    ⟨⟨post, by simp [split]⟩, count.trans (d.toRowRun.capturePositions _).2.1, d.toRowRun.finalBoundary.2.2⟩
  have points : ExitHistory.Points d.store d.f.act g.name y := by
    refine ⟨held, ts, root, targets, ?_⟩
    rcases mem with target | under
    · exact .inl (.inl ⟨q, target, at_⟩)
    · rcases List.mem_append.1 under with base | key
      · obtain ⟨z, is, rfl⟩ := List.mem_map.1 base
        exact .inl (.inr ⟨z, Option.mem_toList.1 is, at_⟩)
      · exact .inr ⟨q, key, at_⟩
  obtain ⟨inv, keys⟩ := RootsLive.boundary_live d.toRowRun cut.1
  have live : y ∈ (d.captures (pre ++ [e])).input.live := by
    rcases RootsLive.boundary_tracks d cut noBegin g there valid y points with ⟨l, hl, eq⟩ | ⟨k, hk, eq⟩
    · exact inv.targets g there valid l hl y eq
    · exact keys g there valid k hk y eq
  have fit := (RowBoundary.boundary_sound d.toRowContext (EntryKeys.entryKeySetsHeld d.toRowContext)
    (RowShape.endShaped d) _ (pre ++ [e]) d.store d.events rfl cut).shaped.1
  have none_ : boundaryHoles d.toRowContext.toInput (pre ++ [e]) = [] := by
    unfold boundaryHoles
    split
    · rfl
    · exact holes
  rw [none_] at fit
  exact RootsLive.owned_root fit (inv.own y live) live

end Rows

/-! ## What a row's records leave of a root -/

section Records

variable {P : Type} {r : StrandReach} {start row : Row P} {initial u : Store} {acc : List RowEvent} {X : Root}

/-- Each record of a prefix is one an access before the cut made. -/
theorem record_access (path : RowPrefix r start initial row u acc) {ev : RowEvent} (mem : ev ∈ acc) :
    ∃ row s prior a added next t, RowPrefix r start initial row s prior ∧ RowAdvance r row s a added next t ∧
      ev ∈ added := by
  induction path with
  | entry => cases mem
  | step before move ih =>
    rcases List.mem_append.1 mem with old | new
    · exact ih old
    · exact ⟨_, _, _, _, _, _, _, before, move, new⟩

theorem write_recorded {a : Access} {p : Place} {v : Held} : RowEvent.access a none ∈ RowEvent.ofWrite a p v := by
  unfold RowEvent.ofWrite
  split <;> exact List.mem_cons_self

/-- A root consumed whole holds nothing where no write among the records was at
it. -/
theorem emptied_stays (path : RowPrefix r start initial row u acc)
    (away : ∀ a z, RowEvent.access a z ∈ acc → a.kind = .write → a.place.root ≠ X)
    (taken : ∃ a z, RowEvent.access a z ∈ acc ∧ a.kind = .consume ∧ a.place = ⟨X, []⟩) : u.root? X = none := by
  induction path with
  | entry =>
    obtain ⟨_, _, mem, _⟩ := taken
    cases mem
  | step before move ih =>
    have old := ih fun a z mem => away a z (List.mem_append_left _ mem)
    have wrote : ∀ {s t : Store} {p : Place} {v : Held}, s.put p (some v) = some t → p.root ≠ X →
        s.root? X = none → t.root? X = none := by
      intro s t p v put apart none_
      obtain ⟨w, rfl, _⟩ := Occupancy.put_root put
      rw [Store.root?_setRoot_ne _ _ _ _ (Ne.symm apart)]
      exact none_
    obtain ⟨a', z, mem, kind, whole⟩ := taken
    cases move with
    | read ha hd hg =>
      refine old ⟨a', z, (List.mem_append.1 mem).resolve_right fun new => ?_, kind, whole⟩
      injection List.mem_singleton.1 new with is _
      rw [is, ha] at kind
      exact absurd kind (by simp)
    | consume ha hd hg hp =>
      obtain ⟨w, rfl, empty, _⟩ := Occupancy.put_root hp
      rcases List.mem_append.1 mem with earlier | new
      · have gone := old ⟨a', z, earlier, kind, whole⟩
        rw [Store.root?_setRoot_ne _ _ _ _ (fun same => by
          rw [FrameStep.get?_of_root?_none (by rw [← same]; exact gone)] at hg
          cases hg)]
        exact gone
      · injection List.mem_singleton.1 new with is _
        rw [is] at whole
        have root := congrArg Place.root whole
        have nothing := empty (congrArg Place.path whole)
        dsimp only at root
        rw [root, nothing]
        exact Store.root?_setRoot_self _ _ _
    | write ha hd hp =>
      refine wrote hp (away _ none (List.mem_append_right _ write_recorded) (by rw [ha])) (old ⟨a', z, ?_, kind, whole⟩)
      refine (List.mem_append.1 mem).resolve_right fun new => ?_
      rcases ofWrite_mem new with is | ⟨_, is⟩
      · injection is with is _
        rw [is, ha] at kind
        exact absurd kind (by simp)
      · cases is
    | @claim _ _ _ _ _ _ value _ ha hd hg hu hp =>
      have earlier := (List.mem_append.1 mem).resolve_right fun new => by
        injection List.mem_singleton.1 new with is _
        rw [is, ha] at kind
        exact absurd kind (by simp)
      have gone := old ⟨a', z, earlier, kind, whole⟩
      cases value with
      | none =>
        rw [← Option.some.inj hp]
        exact gone
      | some v =>
        exact wrote hp (away _ _ (List.mem_append_right _ (List.mem_singleton.2 rfl)) (by rw [ha])) gone

/-- A reference bound to places apart from the root leaves it unselected. -/
theorem Unselected.bind {t : History} {x q : Root} {e : Event} {ts : List Place} {base : RefSupport}
    (un : Unselected t x) (kind : e.kind = .refBind q ts base)
    (away : ∀ p, p ∈ ts ∨ p ∈ base.places → p.root ≠ x) : Unselected (t.push e) x := by
  intro b i ts' base' last valid p mem
  rw [Creation.last_push, kind] at last
  dsimp only at last
  by_cases same : q = b
  · have yes : (q == b) = true := beq_iff_eq.2 same
    rw [ite_eq_left yes] at last
    injection last with eq
    injection eq with _ eq
    injection eq with targets support
    rw [← targets, ← support] at mem
    exact away p mem
  · have no : ¬ (q == b) = true := by simpa using same
    rw [ite_eq_right no] at last
    rw [valid_after_bind kind same] at valid
    exact un b i ts' base' last valid p mem

/-- Records that bind no reference into the root leave it unselected. -/
theorem unselected_records (m : Machine P) (s : StrandId) : ∀ (more : List RowEvent) {acc : List RowEvent},
    Unselected (m.emit s (acc.map RowEvent.toEvKind)).trace X →
    (∀ q ts base, RowEvent.refBind q ts base ∈ more → ∀ p, p ∈ ts ∨ p ∈ base.places → p.root ≠ X) →
    Unselected (m.emit s ((acc ++ more).map RowEvent.toEvKind)).trace X
  | [], acc, un, _ => by
    rw [List.append_nil]
    exact un
  | ev :: more, acc, un, away => by
    have one : Unselected (m.emit s ((acc ++ [ev]).map RowEvent.toEvKind)).trace X := by
      rcases trace_snoc m s acc ev with same | ⟨e, kind, eq⟩
      · rw [same]
        exact un
      · rw [eq]
        cases ev with
        | access a v =>
          refine un.push fun _ _ _ h => ?_
          rw [kind] at h
          cases h
        | refBind q ts base => exact un.bind kind (away q ts base List.mem_cons_self)
    have rest := unselected_records m s more one fun q ts base mem => away q ts base (List.mem_cons_of_mem _ mem)
    rw [List.append_assoc] at rest
    exact rest

end Records

/-- The machine after a row has the trace of the row's records. -/
theorem after_trace {P : Type} (m : Machine P) (s : StrandId) (store : Store) (events : List RowEvent) :
    (m.afterRow s store events).trace = (m.emit s (events.map RowEvent.toEvKind)).trace := by
  unfold Machine.afterRow
  rw [ExitSeparate.noteClaims_trace, emit_trace_store]

/-! ## A row that ends with a write -/

section Spent

/-- A record that writes elsewhere than at the root `X`, and binds references to
machine names only. -/
def KeepsOff (X : Root) : RowEvent → Prop
  | .access a _ => a.kind = .write → a.place.root ≠ X
  | .refBind q _ _ => ∃ act n, q = .binding act n ∧ machineName n = true

section Done

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- Of a completed row that consumes a whole binding and ends with a write, no
valid reference goes into the binding, the one it writes included. -/
theorem spent_done (d : RowDone C P Ty) (noBegin : ∀ e ∈ d.node.evs, ∀ n p guard, e ≠ .atomicBegin n p guard)
    (holes : d.ctl.pendingDest = []) {y : String} {q : Place} {v : Held} {ctl : Control P} {u : Store}
    {acc : List RowEvent}
    (path : RowPrefix d.st.reach d.start d.m.store (.write q v (.finish ctl)) u acc)
    (change : RowAdvance d.st.reach (.write q v (.finish ctl)) u { kind := .write, place := q }
      (RowEvent.ofWrite { kind := .write, place := q } q v) (.finish ctl) d.store)
    (put : u.put q (some v) = some d.store)
    (events : d.events = acc ++ RowEvent.ofWrite { kind := .write, place := q } q v)
    {pre more : List RowEvent} {a : Access} {z : Option Held} (split : acc = pre ++ RowEvent.access a z :: more)
    (taken : a.kind = .consume) (unmarked : a.updateTarget = false)
    (whole : a.place = ⟨.binding d.f.act y, []⟩)
    (away : ∀ b z, RowEvent.access b z ∈ acc → b.kind = .write → b.place.root ≠ .binding d.f.act y)
    (aside : ∀ ev ∈ more, KeepsOff (.binding d.f.act y) ev) :
    Unselected (d.m.emit d.strand (d.events.map RowEvent.toEvKind)).trace (.binding d.f.act y) := by
  have ran : execRow d.st.reach d.start d.m.store [] = .ok d.store d.events d.ctl := d.result
  have empty : u.root? (.binding d.f.act y) = none :=
    emptied_stays path away ⟨a, z, by rw [split]; exact List.mem_append_right _ List.mem_cons_self, taken, whole⟩
  have immediate : a.deferred = [] := by
    obtain ⟨_, _, _, c, added, _, _, _, step, mem⟩ := record_access path
      (show RowEvent.access a z ∈ acc by rw [split]; exact List.mem_append_right _ List.mem_cons_self)
    have inside : a ∈ RowEvent.accesses added := List.mem_filterMap.2 ⟨_, mem, rfl⟩
    rw [step.one_access, List.mem_singleton] at inside
    subst a
    cases step with
    | read ha _ _ | consume ha _ _ _ | write ha _ _ | claim ha _ _ _ _ => rw [ha]
  have consumed : Unselected (d.m.emit d.strand ((pre ++ [RowEvent.access a z]).map RowEvent.toEvKind)).trace
      (.binding d.f.act y) :=
    unselected_emit (ExitHistory.recording d.reached) taken unmarked immediate whole fun _ mem => absurd mem List.not_mem_nil
  have same : d.events = (pre ++ [RowEvent.access a z]) ++
      (more ++ RowEvent.ofWrite { kind := .write, place := q } q v) := by
    rw [events, split]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [same]
  refine unselected_records d.m d.strand _ consumed fun r ts base mem p under root => ?_
  rcases List.mem_append.1 mem with early | late
  · -- A reference written before the last access is written to a machine name.
    obtain ⟨act, n, eq, machine⟩ := aside _ early
    have there : RowEvent.refBind r ts base ∈ acc := by
      rw [split]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ early)
    obtain ⟨row₁, s₁, prior₁, a₁, added₁, next₁, t₁, path₁, move₁, there⟩ := record_access path there
    let x : RowAccess d.toRowRun := ⟨row₁, s₁, prior₁, a₁, added₁, next₁, t₁, path₁, move₁,
      (move₁.runs prior₁).symm.trans ((CutRow.path_runs path₁).symm.trans ran)⟩
    obtain ⟨name, same, user⟩ := bound_user d x there noBegin
    rw [← (Root.binding.inj (eq.symm.trans same)).2, machine] at user
    cases user
  · -- What the last write binds has its places at bindings that hold values.
    let last : RowAccess d.toRowRun := ⟨_, u, acc, _, _, _, d.store, path, change,
      (change.runs acc).symm.trans ((CutRow.path_runs path).symm.trans ran)⟩
    have shape : q.path = [] ∧ v.targets = some ts ∧ r = q.root ∧ base = v.support := by
      unfold RowEvent.ofWrite at late
      split at late
      · rename_i path_ targets
        rcases List.mem_cons.1 late with eq | late
        · cases eq
        · cases List.mem_singleton.1 late
          exact ⟨path_, targets, rfl, rfl⟩
      · cases List.mem_singleton.1 late
    obtain ⟨path_, targets, rfl, rfl⟩ := shape
    obtain ⟨held, eq, is, _⟩ := Occupancy.put_root put
    have holds : d.store.root? q.root = some v := by
      rw [eq, is path_, Store.root?_setRoot_self]
    obtain ⟨value, there⟩ : ∃ value, d.store.root? (.binding d.f.act y) = some (.owned value) :=
      bound_owned d last rfl holes (r := q.root) (ts := ts) (held := v) late noBegin holds targets under root
    by_cases same : q.root = .binding d.f.act y
    · rw [← same, holds] at there
      rw [Option.some.inj there] at targets
      simp [Held.targets] at targets
    · rw [eq, Store.root?_setRoot_ne _ _ _ _ (Ne.symm same), empty] at there
      cases there

end Done

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {f : Frame SourcePt}
  {strand : Strand SourcePt} {s : StrandId}

/-- **A row that consumes a whole binding and ends with a write leaves no valid
reference into the binding**, the reference it writes included. -/
theorem spent_by_write {env : Env} {start : EntryStart} {received : start.Formed} {w : Witness R}
    {permits : HostPermits} (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (ready : Ready m s f) (found : m.strand? s = some strand) (plain : strand.reach.redirect = [])
    {y : String} {q : Place} {v : Held} {ctl c : Control SourcePt} {u store : Store} {acc events : List RowEvent}
    (path : RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store (.write q v (.finish ctl)) u acc)
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events c)
    (ordinary : ∀ {Ty : Type} (n : Node Ty), ctl.waitingBinder n = []) (holes : ctl.pendingDest = [])
    {pre more : List RowEvent} {a : Access} {z : Option Held} (split : acc = pre ++ RowEvent.access a z :: more)
    (taken : a.kind = .consume) (unmarked : a.updateTarget = false)
    (whole : a.place = ⟨.binding f.readAct y, []⟩)
    (away : ∀ b z, RowEvent.access b z ∈ acc → b.kind = .write → b.place.root ≠ .binding f.readAct y)
    (aside : ∀ ev ∈ more, KeepsOff (.binding f.readAct y) ev) :
    Unselected (m.emit s (events.map RowEvent.toEvKind)).trace (.binding f.readAct y) := by
  rw [Others.read_ready (h.runsAt free reach).toLandsAt ready] at whole away aside ⊢
  letI := R.bodyTypes src
  obtain ⟨owned, run⟩ := row_runs (h.runsAt free reach) ready found
  obtain ⟨callers, stack⟩ := run.2.2.2.2.2
  let b : Access := { kind := .write, place := q }
  obtain ⟨t, change, put⟩ : ∃ t, RowAdvance strand.reach (.write q v (.finish ctl)) u b (RowEvent.ofWrite b q v)
      (.finish ctl) t ∧ u.put q (some v) = some t := by
    obtain ⟨added, after, t, step⟩ : ∃ added after t, RowAdvance strand.reach (.write q v (.finish ctl)) u
        { kind := .write, place := q.redirectBy strand.reach.redirect } added after t :=
      row_goes (h.runsAt free reach) (h.tries free) ready found path
    cases step with
    | write _ hd hp =>
      rw [plain] at hd hp
      exact ⟨_, .write (by rw [plain]; rfl) hd hp, hp⟩
  have fin : execRow strand.reach (.finish ctl) t (acc ++ RowEvent.ofWrite b q v) = .ok store events c :=
    (change.runs acc).symm.trans ((CutRow.path_runs path).symm.trans ran)
  have ends := fin
  rw [execRow] at ends
  injection ends with same_store same_events same_ctl
  subst same_store same_events same_ctl
  have result : (w.realized src env start received).result m strand f =
      .ok t (acc ++ RowEvent.ofWrite b q v) ctl := ran
  obtain ⟨fn, j, body, node, input, out, at_⟩ := SharesKept.at_of owned run result
  let d := SharesKept.contextOf owned (h.runsAt free reach).owned.2 run stack result at_
  have noBegin : ∀ e ∈ d.node.evs, ∀ n p guard, e ≠ .atomicBegin n p guard := by
    rintro e mem n p guard rfl
    have only := d.toRowRun.atomic_only mem
    obtain ⟨_, waits, _⟩ := (RowBegins.control_waits (node := node) at_.control only).2 n
      (List.mem_map.mpr ⟨(n, p), List.mem_append_right _ List.mem_cons_self, rfl⟩)
    rw [ordinary] at waits
    exact False.elim (List.not_mem_nil waits)
  exact spent_done d noBegin holes path change put rfl split taken unmarked whole away aside

end Spent

end Kernel.FormsProof
