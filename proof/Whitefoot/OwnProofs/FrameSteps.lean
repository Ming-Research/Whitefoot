module

public import Whitefoot.OwnProofs.RowEdits
public import Whitefoot.OwnProofs.ExitLanding
public import Whitefoot.OwnProofs.ExitPending
public import Whitefoot.ConcurrencyProof.FrameStep
public import Whitefoot.ConcurrencyProof.MemberPlaceFrame
public import Whitefoot.OwnProofs.RecordlessRuns

/-!
# One induction over a run for a fact of a frame and its callers

A fact of each frame of each strand, read with the frames below it, holds
at every machine a realized run reaches when it holds at the start; when the
row of a running frame leaves it at the next point of its control; when a
call, a self-tail transfer or a start gives it at the new frame; and when a step that keeps the
references and the last bindings of every activation of a frame keeps it.
A frame waiting at a join or an atomic statement is read at the point where
its strand resumes and at its own point. Only a frame whose statement is
open reads its strand's holding, so a change of the holding is read by the
others with any holding, when no frame below them has an open statement
either. The records of an activation a call, a self-tail transfer or a start
begins are those of its arguments, since no earlier record names an activation not yet begun.

A self-tail transfer puts its new frame in the place of the running one, which
the strand still owes the releases and the end of [FN-10]. What such an activation
was is read by a second fact (`Tracking.Gone`), kept until its end.

Root tracking (`ExitFrames.lean`), the origins of state selections
(`StateRuns.lean`), the holding of the states a frame names
(`StateHeld.lean`), the names that hold references (`ReferenceNames.lean`),
the saved calls (`CallHistory.lean`), the statement bindings no caller holds
(`OpenBelow.lean`), the callers of a function that waits
(`WaitingAbove.lean`), the authority to write a state
(`WritableStates.lean`), the reference variables that hold a run
(`ReferenceTracking.lean`) and the records of the bound reference variables
(`BoundRecords.lean`) are instances of this induction.
-/

@[expose] public section


namespace Kernel.FrameSteps

open ExitHistory Strands Creation

variable {C P Ty : Type}

/-! ## The last bindings a step keeps -/

/-- No root's last binding changes. -/
def Silent (t t' : History) : Prop :=
  ∀ r, lastBind t' r = lastBind t r

/-- No binding of activation `a` has a new last binding. -/
def Quiet (a : ActId) (t t' : History) : Prop :=
  ∀ name, lastBind t' (.binding a name) = lastBind t (.binding a name)

theorem Silent.refl (t : History) : Silent t t := fun _ => rfl

theorem Silent.trans {t t' t'' : History} (h : Silent t t') (k : Silent t' t'') : Silent t t'' :=
  fun r => (k r).trans (h r)

theorem Silent.quiet {t t' : History} (h : Silent t t') (a : ActId) : Quiet a t t' :=
  fun _ => h _

theorem Quiet.trans {a : ActId} {t t' t'' : History} (h : Quiet a t t') (k : Quiet a t' t'') :
    Quiet a t t'' :=
  fun name => (k name).trans (h name)

private theorem quiet_push (t : History) (e : Event) {a : ActId}
    (q : ∀ r ts b, e.kind = .refBind r ts b → ∀ name, r ≠ .binding a name) : Quiet a t (t.push e) := by
  intro name
  rw [last_push]
  cases hk : e.kind <;> first | rfl | simp [q _ _ _ hk name]

theorem quiet_append {t : History} {s o : StrandId} {ks : List EvKind} {a : ActId}
    (hq : ∀ k ∈ ks, ∀ r ts b, k = .refBind r ts b → ∀ name, r ≠ .binding a name) :
    Quiet a t (appendEvents t s o ks) := by
  induction ks generalizing t with
  | nil => rw [append_nil]; exact fun _ => rfl
  | cons k ks ih =>
    rw [append_cons]
    exact (quiet_push t _ (hq k List.mem_cons_self)).trans
      (ih fun x hx => hq x (List.mem_cons_of_mem _ hx))

theorem silent_append {t : History} {s o : StrandId} {ks : List EvKind}
    (hq : ∀ k ∈ ks, ∀ r ts b, k ≠ .refBind r ts b) : Silent t (appendEvents t s o ks) := by
  induction ks generalizing t with
  | nil => rw [append_nil]; exact Silent.refl t
  | cons k ks ih =>
    rw [append_cons]
    refine Silent.trans ?_ (ih fun x hx => hq x (List.mem_cons_of_mem _ hx))
    intro r
    rw [last_push]
    have hk := hq k List.mem_cons_self
    revert hk
    cases k <;> intro hk <;> first | rfl | exact (hk _ _ _ rfl).elim

theorem emit_silent {t : History} {x : Machine P} (base : x.trace = t) (sid : StrandId)
    (ks : List EvKind) (hq : ∀ k ∈ ks, ∀ r ts b, k ≠ .refBind r ts b) :
    Silent t (x.emit sid ks).trace := by
  subst base
  unfold Machine.emit
  split
  · exact silent_append hq
  · exact Silent.refl _

theorem emit_quiet {t : History} {x : Machine P} (base : x.trace = t) (sid : StrandId)
    (ks : List EvKind) {a : ActId}
    (hq : ∀ k ∈ ks, ∀ r ts b, k = .refBind r ts b → ∀ name, r ≠ .binding a name) :
    Quiet a t (x.emit sid ks).trace := by
  subst base
  unfold Machine.emit
  split
  · exact quiet_append hq
  · exact fun _ => rfl

/-- An emission after a step that keeps every last binding keeps them. -/
theorem emit_then {t : History} {x : Machine P} (base : Silent t x.trace) (sid : StrandId)
    (ks : List EvKind) (hq : ∀ k ∈ ks, ∀ r ts b, k ≠ .refBind r ts b) :
    Silent t (x.emit sid ks).trace :=
  base.trans (emit_silent (x := x) rfl sid ks hq)

theorem installed_trace (x : Machine P) (y : Strand P) : (x.setStrand y).trace = x.trace := rfl

theorem counts_trace (x : Machine P) (o : StrandId) (c : Counts) :
    (x.setCounts o c).trace = x.trace := rfl

private theorem drops_trace (x : Machine P) (acts : List ActId) :
    (x.dropActivations acts).trace = x.trace := rfl

/-- The binding events of a call or a start bind only the new activation. -/
theorem bind_quiet {t : History} {x : Machine P} (base : x.trace = t) (sid : StrandId) (act : ActId)
    (args : List (String × Held)) (more : List EvKind)
    (plain : ∀ k ∈ more, ∀ r ts b, k ≠ .refBind r ts b) {a : ActId} (ne : a ≠ act) :
    Quiet a t (x.emit sid (more ++ bindEvents act args)).trace := by
  refine emit_quiet base sid _ ?_
  intro k hk r ts b eq name same
  rcases List.mem_append.mp hk with hk | hk
  · exact plain k hk r ts b eq
  obtain ⟨⟨y, v⟩, _, hv⟩ := List.mem_filterMap.mp hk
  obtain ⟨ts', _, rfl⟩ := Option.map_eq_some_iff.mp hv
  simp only [EvKind.refBind.injEq] at eq
  rw [← eq.1] at same
  exact ne (Root.binding.inj same).1.symm

/-- A last binding after some events is one of theirs or the earlier one. -/
theorem bound_or_old {r : Root} {s o : StrandId} {i : Nat} {ts : List Place}
    {base : RefSupport} (ks : List EvKind) : ∀ t : History, lastBind (appendEvents t s o ks) r = some (i, ts, base) →
      EvKind.refBind r ts base ∈ ks ∨ lastBind t r = some (i, ts, base) := by
  induction ks with
  | nil =>
    intro t h
    rw [append_nil] at h
    exact .inr h
  | cons k ks ih =>
    intro t h
    rw [append_cons] at h
    rcases ih _ h with new | old
    · exact .inl (List.mem_cons_of_mem _ new)
    rw [last_push] at old
    cases k
    case refBind q ts' b =>
      dsimp only at old
      split at old
      · rename_i same
        simp only [Option.some.injEq, Prod.mk.injEq] at old
        obtain ⟨_, e₁, e₂⟩ := old
        rw [← e₁, ← e₂, ← beq_iff_eq.mp same]
        exact .inl List.mem_cons_self
      · exact .inr old
    all_goals exact .inr old

/-- No binding of activation `a` is recorded. -/
def Unrecorded (t : History) (a : ActId) : Prop :=
  ∀ name, lastBind t (.binding a name) = none

/-- Each last binding of activation `a` is one of the arguments `args`, with
that value's targets and support. -/
def Passed (t : History) (a : ActId) (args : List (String × Held)) : Prop :=
  ∀ name k ts support, lastBind t (.binding a name) = some (k, ts, support) →
    ∃ v, (name, v) ∈ args ∧ v.targets = some ts ∧ v.support = support

/-- The binding events of a call or a start are all the records of the new
activation when it had none. -/
theorem bind_passed {t : History} {x : Machine P} (base : x.trace = t) (sid : StrandId) (act : ActId)
    (args : List (String × Held)) (more : List EvKind)
    (plain : ∀ k ∈ more, ∀ r ts b, k ≠ .refBind r ts b) (new : Unrecorded t act) :
    Passed (x.emit sid (more ++ bindEvents act args)).trace act args := by
  subst base
  intro name k ts b last
  unfold Machine.emit at last
  split at last
  · rcases bound_or_old _ _ last with mem | old
    · rcases List.mem_append.mp mem with mem | mem
      · exact (plain _ mem _ _ _ rfl).elim
      · obtain ⟨⟨y, v⟩, hv, eq⟩ := List.mem_filterMap.mp mem
        obtain ⟨ts', ht, eq⟩ := Option.map_eq_some_iff.mp eq
        simp only [EvKind.refBind.injEq] at eq
        obtain ⟨root, rfl, rfl⟩ := eq
        cases root
        exact ⟨v, hv, ht, rfl⟩
    · rw [new name] at old
      cases old
  · cases (new name).symm.trans last

/-- A last binding after the binding events of a call or a start is the one
before them, or that of an argument. -/
theorem bind_origin {t : History} {x : Machine P} (base : x.trace = t) (sid : StrandId) (act : ActId)
    (args : List (String × Held)) (more : List EvKind) (plain : ∀ k ∈ more, ∀ r ts b, k ≠ .refBind r ts b)
    {r : Root} {i : Nat} {ts : List Place} {b : RefSupport}
    (last : lastBind (x.emit sid (more ++ bindEvents act args)).trace r = some (i, ts, b)) :
    lastBind t r = some (i, ts, b) ∨ ∃ z ∈ args, z.2.targets = some ts ∧ z.2.support = b := by
  subst base
  unfold Machine.emit at last
  split at last
  · rcases bound_or_old _ _ last with mem | old
    · rcases List.mem_append.mp mem with mem | mem
      · exact (plain _ mem _ _ _ rfl).elim
      · obtain ⟨⟨y, v⟩, hv, eq⟩ := List.mem_filterMap.mp mem
        obtain ⟨ts', ht, eq⟩ := Option.map_eq_some_iff.mp eq
        simp only [EvKind.refBind.injEq] at eq
        obtain ⟨_, rfl, rfl⟩ := eq
        exact .inr ⟨(y, v), hv, ht, rfl⟩
    · exact .inl old
  · exact .inl last

/-! ## Steps that make no binding event -/

variable {m n : Machine P}

private theorem life_write {sid : StrandId} {holding : List ObjId} {dest : Place} {v : Held}
    (he : lifecycleWrite m sid holding dest v = .ok n) (hv : v.targets = none) :
    Silent m.trace n.trace := by
  simp only [lifecycleWrite] at he
  split at he
  · cases he
    refine emit_silent (by rfl) _ _ ?_
    cases hp : dest.path <;> simp [EvKind.ofWrite, RowEvent.ofWrite, hp, hv, RowEvent.toEvKind]
  · cases he

theorem pairs_silent {sid : StrandId} {holding : List ObjId} :
    ∀ {xs : List (Place × Held)} {m n : Machine P}, writePairs m sid holding xs = .ok n →
      (∀ q ∈ xs, q.2.targets = none) → Silent m.trace n.trace := by
  intro xs
  induction xs with
  | nil =>
    intro m n he _
    simp only [writePairs] at he
    cases he
    exact Silent.refl _
  | cons x xs ih =>
    intro m n he hv
    obtain ⟨p, v⟩ := x
    simp only [writePairs] at he
    split at he
    · rename_i hw
      exact (life_write hw (hv _ List.mem_cons_self)).trans
        (ih he fun q hq => hv q (List.mem_cons_of_mem _ hq))
    · cases he

private theorem mark_silent (x : Machine P) (k : Nat) : Silent x.trace (x.markHost k).trace :=
  HostCalls.lastBind_kinds (HostCalls.mark_kinds x k)

/-- A read of an external input writes a value alone. -/
private theorem input_step {env : Env} {st : Strand P} {f : Frame P} {callers : List (Frame P)}
    {dest : Place} {p : P} {accs : List Access} {eff e : List Effect}
    (vals : HostCalls.supplied env m f.origin (.input dest p))
    (hc : applyControl env m st f callers (.input dest p) accs eff = .next n e) :
    StackOrder.Filled [] m.store n.store ∧ Silent m.trace n.trace := by
  refine ⟨StackOrder.Filled.input .refl vals hc, ?_⟩
  simp only [applyControl] at hc
  split at hc
  · rename_i hw
    cases hc
    have written := life_write hw vals
    exact written
  · cases hc

/-- A host call writes nothing where it waits, and values alone where it does
not. -/
private theorem host_step {env : Env} {st : Strand P} {f : Frame P} {callers : List (Frame P)}
    {name : String} {args : List Owned} {waits : Bool} {dest : Place} {writes : List Place} {p : P}
    {accs : List Access} {eff e : List Effect}
    (vals : HostCalls.supplied env m f.origin (.host name args waits dest writes p))
    (hc : applyControl env m st f callers (.host name args waits dest writes p) accs eff = .next n e) :
    StackOrder.Filled [] m.store n.store ∧ Silent m.trace n.trace := by
  refine ⟨StackOrder.Filled.host .refl vals hc, ?_⟩
  simp only [applyControl] at hc
  cases waits with
  | true =>
    simp only [↓reduceIte] at hc
    split at hc
    · cases hc
    · cases hc
      rw [installed_trace]
      exact emit_silent (by rfl) _ _ (by simp)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hc
    split at hc
    · cases hc
    · rename_i hw
      split at hc
      · rename_i hw'
        cases hc
        have given := HostCalls.host_pairs (at' := st.reached) vals
        have first := pairs_silent hw given.2
        have second := life_write hw' given.1
        rw [installed_trace]
        exact Silent.trans (Silent.trans (emit_silent (by rfl) _ _ (by simp)) first) second
      · cases hc

private theorem end_step {env : Env} {st : Strand P} {f : Frame P} {callers : List (Frame P)}
    {name : String} {args : List Owned} {status : Held} {dest : Option Place} {accs : List Access} {eff e : List Effect}
    (hc : applyControl env m st f callers (.endExecution name args status dest) accs eff = .next n e) :
    n.ended ≠ none ∧ Silent m.trace n.trace := by
  simp only [applyControl] at hc
  split at hc
  · cases hc
  · cases hc
    refine ⟨?_, emit_silent (by rfl) _ _ (by simp)⟩
    intro live
    change (({ m with ended := some [status] } : Machine P).emit _ _).ended = none at live
    unfold Machine.emit at live
    split at live <;> cases live

private theorem joined_silent {sid : StrandId} {reach : StrandReach} :
    ∀ {ids : List StrandId} {m n : Machine P}, joinResults m sid reach ids = .ok n →
      (∀ x ∈ m.strands, ∀ v, x.result = some v → v.targets = none) → Silent m.trace n.trace := by
  intro ids
  induction ids with
  | nil =>
    intro m n he _
    simp only [joinResults] at he
    cases he
    exact Silent.refl _
  | cons i ids ih =>
    intro m n he plain
    simp only [joinResults] at he
    cases hx : m.strand? i with
    | none =>
      simp only [hx] at he
      exact ih he plain
    | some x =>
      simp only [hx] at he
      cases hd : x.resultTo with
      | none =>
        simp only [hd] at he
        exact ih he plain
      | some d =>
        cases hv : x.result with
        | none => simp [hd, hv] at he
        | some v =>
          simp only [hd, hv] at he
          cases hw : lifecycleWrite m sid reach.writeHolding (d.redirectBy reach.redirect) v with
          | error err => simp [hw] at he
          | ok y =>
            simp only [hw] at he
            have pv := plain x (List.mem_of_find?_eq_some hx) v hv
            refine (life_write hw pv).trans (ih he ?_)
            rw [lifecycleWrite_strands hw]
            exact plain

private theorem created_silent {sid : StrandId} {holding : List ObjId} {o : ObjId} {k : ObjKind}
    {walk : Owned → List ObjId} {v : Owned} {d : Place}
    (he : create m sid holding o k walk v d = .ok n) : Silent m.trace n.trace := by
  unfold create at he
  exact (emit_silent (by rfl) _ _ (by simp)).trans (life_write he rfl)

private theorem shared_silent {sid : StrandId} {holding : List ObjId} {o : ObjId} {d : Place}
    (he : share m sid holding o d = .ok n) : Silent m.trace n.trace := by
  simp only [share] at he
  repeat' split at he
  all_goals first
    | (cases he; done)
    | exact (emit_silent (by rfl) _ _ (by simp)).trans (life_write he rfl)

private theorem endOne_silent {sid : StrandId} {o : ObjId} {r : Option Place} {ps : List Pending}
    (he : endHandle m sid o r = .ok (n, ps)) : Silent m.trace n.trace := by
  simp only [endHandle] at he
  repeat' split at he
  all_goals first
    | (cases he; done)
    | (cases he; exact emit_silent (by rfl) _ _ (by simp))

private theorem endMany_silent {sid : StrandId} {os : List ObjId} {ps : List Pending}
    (he : endHandles m sid os = .ok (n, ps)) : Silent m.trace n.trace := by
  induction os generalizing m ps with
  | nil => simp only [endHandles] at he; cases he; exact Silent.refl _
  | cons o os ih =>
    simp only [endHandles] at he
    split at he
    · cases he
    · rename_i y ys hy
      split at he
      · cases he
      · rename_i z zs hz
        cases he
        exact (endOne_silent hy).trans (ih hz)

private theorem complete_silent {sid : StrandId} {os : List ObjId} {ps : List Pending}
    (he : completeStatement m sid os = .ok (n, ps)) : Silent m.trace n.trace := by
  induction os generalizing m ps with
  | nil => simp only [completeStatement] at he; cases he; exact Silent.refl _
  | cons o os ih =>
    simp only [completeStatement] at he
    split at he
    · cases he
    · rename_i y ys hy
      split at he
      · cases he
      · rename_i z zs hz
        cases he
        exact ((emit_silent (by rfl) _ [.atomicEnd o] (by simp)).trans (endOne_silent hy)).trans (ih hz)

private theorem release_silent {p : Place} {walk : Owned → List ObjId} {sid : StrandId}
    {ps : List Pending} (he : Kernel.release walk m sid p = .ok (n, ps)) : Silent m.trace n.trace := by
  simp only [Kernel.release] at he
  split at he
  · rename_i x store _ hp
    have ha : Silent m.trace (({ m with store } : Machine P).emit sid
        [.access { kind := .consume, place := p }]).trace := emit_silent (by rfl) _ _ (by simp)
    repeat' split at he
    all_goals first
      | (cases he; exact ha)
      | exact ha.trans ((emit_silent (by rfl) _ [.free _] (by simp)).trans (endMany_silent he))
      | exact ha.trans (endMany_silent he)
  · cases he

private theorem closed_silent {p d : Place} {holding : List ObjId} {sid : StrandId} {ps : List Pending}
    (he : Kernel.close m sid holding p d = .ok (n, ps)) : Silent m.trace n.trace := by
  simp only [Kernel.close] at he
  split at he
  · rename_i o store _ _ _ _
    have ha : Silent m.trace (({ m with store } : Machine P).emit sid
        [.access { kind := .consume, place := p }, .close o]).trace := emit_silent (by rfl) _ _ (by simp)
    exact ha.trans (endOne_silent he)
  · cases he
  · cases he

private theorem life_silent {o : ObjId} {recv : Option Place} {sid : StrandId} {ps : List Pending}
    (he : endOfLife m sid o recv = .ok (n, ps)) : Silent m.trace n.trace := by
  simp only [endOfLife] at he
  repeat' split at he
  all_goals first
    | (cases he; done)
    | (cases he; exact emit_silent (by rfl) _ _ (by simp))
    | (cases he
       refine emit_then ?_ _ _ (by simp)
       dsimp only
       refine emit_then ?_ _ _ (by simp)
       exact Silent.refl _)

theorem drop_silent (m : Machine P) (sid : StrandId) (act : ActId) :
    Silent m.trace ((m.emit sid (activationEnd m act)).dropActivation act).trace := by
  unfold Machine.dropActivation
  rw [drops_trace]
  refine emit_silent (by rfl) _ _ ?_
  intro k hk
  obtain ⟨_, rfl⟩ := activationEnd_scope hk
  simp

private theorem lastReturn_silent (m : Machine P) (sid : StrandId) (act : ActId) :
    Silent m.trace (m.lastReturn sid act).trace := by
  rcases Machine.lastReturn_cases m sid act with ⟨_, eq⟩ | ⟨_, eq⟩ <;> rw [eq]
  · exact Silent.refl _
  · exact drop_silent m sid act

private theorem begin_silent {sid : StrandId} {o : ObjId} (he : beginStatement m sid o = .ok n) :
    Silent m.trace n.trace := by
  simp only [beginStatement] at he
  repeat' split at he
  all_goals first
    | (cases he; done)
    | (cases he; exact emit_silent (by rfl) _ _ (by simp))

private theorem begins_silent {sid : StrandId} {os : List ObjId} (he : beginStatements m sid os = .ok n) :
    Silent m.trace n.trace :=
  beginStatements_keeps (R := fun x => Silent m.trace x.trace) (fun _ kept one => kept.trans (begin_silent one))
    (Silent.refl _) he

private theorem owned_pair {xs : List Place} {ys : List Owned} :
    ∀ q ∈ xs.zip (ys.map Held.owned), q.2.targets = none := by
  intro q hq
  obtain ⟨_, hy⟩ := List.of_mem_zip hq
  obtain ⟨y, _, hy⟩ := List.mem_map.mp hy
  rw [← hy]
  rfl

private theorem ret_silent {env : Env} {st : Strand P} {f : Frame P} {callers : List (Frame P)}
    {r : List Owned} {accs : List Access} {eff e : List Effect}
    (hc : applyControl env m st f callers (.ret r) accs eff = .next n e) : Silent m.trace n.trace := by
  cases callers <;> simp only [applyControl] at hc
  all_goals
    repeat' split at hc
    all_goals first
      | (cases hc; done)
      | (cases hc; rw [installed_trace]; exact lastReturn_silent m st.id f.act)
      | (rename_i he; cases hc; rw [installed_trace]; exact life_write he rfl)
      | (rename_i he; cases hc; rw [installed_trace]
         refine (drop_silent m st.id f.act).trans (pairs_silent he ?_)
         intro q hq
         first
           | exact owned_pair q hq
           | (simp at hq; done)
           | (simp at hq; exact owned_pair q hq.2)
           | (split at hq
              · exact owned_pair q hq
              · simp at hq))
      | (cases hc
         refine emit_then ?_ _ _ (by simp)
         exact Silent.refl _)

/-- A join completes by writing results that hold no reference. -/
private theorem join_silent [Code C P] {c : C} {env : Env} {sid : StrandId} {st : Strand P}
    {e : List Effect} {ids : List StrandId} {next : P}
    (hend : m.ended = none) (hs : m.strand? sid = some st) (hc : st.completed = false)
    (hx : m.exhausted env = false) (hp : st.pending = []) (hm : st.mode = .joining ids [] next)
    (results : ∀ x ∈ m.strands, ∀ v, x.result = some v → v.targets = none)
    (step : stepStrand c env m sid = .next n e) : Silent m.trace n.trace := by
  simp only [stepStrand, hend, hs, hc, hx, hp, hm, Bool.false_eq_true, ↓reduceIte] at step
  split at step
  · cases step
  split at step
  · rename_i m₃ h₃
    split at step
    · rename_i m₄ h₄
      cases step
      simp only [reduceCells_nil] at h₃
      cases h₃
      rw [installed_trace, drops_trace]
      refine ((emit_silent (by rfl) sid _ (by simp)).trans (joined_silent h₄ ?_)).trans ?_
      · rw [Machine.emit_strands]
        exact results
      · refine emit_silent (by rfl) sid _ ?_
        intro k hk
        obtain ⟨_, _, mem⟩ := List.mem_flatMap.mp hk
        obtain ⟨_, rfl⟩ := activationEnd_scope mem
        simp
    · cases step
  · cases step

private theorem resume_silent [Code C P] {c : C} {env : Env} {sid : StrandId} {st : Strand P}
    {e : List Effect} {k : Nat} {dest : Place} {writes : List Place} {next : P} {produced : Option Held}
    (hend : m.ended = none) (hs : m.strand? sid = some st) (hc : st.completed = false)
    (hx : m.exhausted env = false) (hp : st.pending = []) (hm : st.mode = .host k dest writes next produced)
    {o : StrandId} (vals : env.inputs.hostValues o k writes = true)
    (given : produced = none ∨ produced = some (env.inputs.hostOutcome o k))
    (step : stepStrand c env m sid = .next n e) : Silent m.trace n.trace := by
  obtain ⟨v, m₁, out, hw, rfl⟩ := HostCalls.resume_step hend hs hc hx hp hm step
  rcases given with none' | some'
  · rw [none'] at out
    cases out
  · rw [some'] at out
    cases out
    rw [installed_trace]
    exact Silent.trans (emit_silent (by rfl) _ _ (by simp))
      (life_write hw (HostCalls.host_pairs (at' := id) vals).1)

/-- The host's production of an outcome records no binding. -/
theorem production_silent [Code C P] {c : C} {env : Env} {sid : StrandId}
    (step : stepAt c env m (.host sid) = some n)
    (vals : ∀ x k dest writes next, m.strand? sid = some x → x.mode = .host k dest writes next none →
      env.inputs.hostValues x.origin k writes = true) : Silent m.trace n.trace := by
  obtain ⟨st, k, dest, writes, next, y, _, hs, _, hm, hn, rfl⟩ := stepAt_host step
  obtain ⟨w, hw, rfl⟩ := HostCalls.produce_step hn
  show Silent m.trace (w.markHost m.trace.size).trace
  exact Silent.trans (Silent.trans (emit_silent (by rfl) _ _ (by simp))
    (pairs_silent hw (HostCalls.host_pairs (vals st k dest writes next hs hm)).2)) (mark_silent w _)

private theorem atomic_silent [Code C P] {c : C} {env : Env} {sid : StrandId} {st : Strand P}
    {e : List Effect} {o : ObjId} {hd : Atomic} {seen : List (Held × Nat)} {next : P}
    (hend : m.ended = none) (hs : m.strand? sid = some st) (hc : st.completed = false)
    (hx : m.exhausted env = false) (hp : st.pending = []) (hm : st.mode = .atomic o hd seen next)
    (step : stepStrand c env m sid = .next n e) : Silent m.trace n.trace := by
  simp only [stepStrand, hend, hs, hc, hx, hp, hm, Bool.false_eq_true, ↓reduceIte, atomicStep] at step
  repeat' split at step
  all_goals first
    | (cases step; done)
    | (cases step; rw [installed_trace]; exact Silent.refl _)
    | (cases step; rw [installed_trace]; refine emit_silent (by rfl) _ _ ?_; simp; done)
    | (cases step
       rw [installed_trace]
       refine emit_silent (by rfl) _ _ fun k hk => ?_
       rcases List.mem_append.mp hk with effect | read
       · obtain ⟨_, _, _, rfl⟩ := Atomic.effects_of effect
         simp
       · obtain ⟨_, _, rfl⟩ := List.mem_map.mp read
         simp)

/-- A strand that owes nothing and runs no row only reads or writes
plain results. It suffices to check those results at the source. -/
theorem waiting_silent [Code C P] {c : C} {env : Env} {sid : StrandId} {st : Strand P}
    {e : List Effect} (hs : m.strand? sid = some st) (hp : st.pending = [])
    (wait : st.mode ≠ .run)
    (joins : ∀ ids cells next, st.mode = .joining ids cells next → cells = [])
    (results : ∀ x ∈ m.strands, ∀ v, x.result = some v → v.targets = none)
    (host : ∀ k d w nx v, st.mode = .host k d w nx (some v) → v.targets = none)
    (step : stepStrand c env m sid = .next n e) : Silent m.trace n.trace := by
  obtain ⟨hend, ⟨x, look, hc⟩, hx⟩ := stepStrand_next_shape step
  obtain rfl := Option.some.inj (hs.symm.trans look)
  cases mode : st.mode with
  | run => exact (wait mode).elim
  | joining ids cells next =>
    obtain rfl := joins ids cells next mode
    exact join_silent hend hs hc hx hp mode results step
  | atomic => exact atomic_silent hend hs hc hx hp mode step
  | host k dest writes next produced =>
    obtain ⟨v, m₁, out, hw, rfl⟩ := HostCalls.resume_step hend hs hc hx hp mode step
    rw [installed_trace]
    exact Silent.trans (emit_silent (by rfl) _ _ (by simp))
      (life_write hw (host k dest writes next v (mode.trans (by rw [out]))))

/-! ## What a step keeps of an activation -/

/-- Every root a reference of activation `a` selects in the later store it
selected in the earlier one, and no binding of `a` has a new last binding. -/
def Holds (u : Store) (t : History) (v : Store) (t' : History) (a : ActId) : Prop :=
  (∀ name r, RootPoints v a name r → RootPoints u a name r) ∧ Quiet a t t'

theorem holds_of {u v : Store} {t t' : History} (keep : Keeps u v) (quiet : Silent t t') (a : ActId) :
    Holds u t v t' a :=
  ⟨keep a, quiet.quiet a⟩

theorem holds_same {u v : Store} {t t' : History} (same : v = u) (quiet : Silent t t') (a : ActId) :
    Holds u t v t' a := by
  subst same
  exact ⟨fun _ _ h => h, quiet.quiet a⟩

theorem kept_of {over : List ActId} {u v : Store} {t t' : History} (steps : StackOrder.Filled over u v)
    (quiet : Silent t t') (a : ActId) : Holds u t v t' a :=
  holds_of (Keeps.plain steps.plain) quiet a

theorem kept_same {u v : Store} {t t' : History} (same : v = u) (quiet : Silent t t') (a : ActId) :
    Holds u t v t' a :=
  holds_same same quiet a

/-- What the row of a frame leaves for the next point of its control, read
with the row's store and trace: the frame at that point, with the holding
the control leaves, and at its own point while its strand waits at a join or
an atomic statement. A strand that waits on the host stands at that next point
already, and one that ends the execution takes no other step. -/
def Lands (At Wait : Store → History → List ObjId → Frame P → List (Frame P) → Prop)
    (u : Store) (t : History) (h : List ObjId) (f : Frame P) (callers : List (Frame P)) :
    Control P → Prop
  | .goto n | .scopeExit _ _ n | .create _ _ _ _ n | .share _ _ n | .close _ _ n | .call _ _ _ n | .start _ _ _ n _
  | .input _ n | .host _ _ _ _ _ n =>
    At u t h { f with point := n } callers
  | .join n | .joinOne _ n => At u t h { f with point := n } callers ∧ Wait u t h f callers
  | .atomicBegin o hd n => At u t (hd.held o) { f with point := n } callers ∧ Wait u t [] f callers
  | .atomicEnd n => At u t [] { f with point := n } callers
  | .ret _ | .tail .. | .endExecution .. => True
  | _ => False

/-- A library row waits nowhere, so it leaves a frame's fact where it holds at
each point the row goes on at. -/
theorem Lands.library {At Wait : Store → History → List ObjId → Frame P → List (Frame P) → Prop}
    {u : Store} {t : History} {h : List ObjId} {f : Frame P} {callers : List (Frame P)} {ctl : Control P}
    (kind : ctl.suppliedRow = true)
    (next : ∀ n ∈ ctl.continuations, At u t h { f with point := n } callers) :
    Lands At Wait u t h f callers ctl := by
  cases ctl <;> first
    | exact (Bool.false_ne_true kind).elim
    | exact next _ (by simp [Control.continuations])
    | exact True.intro

variable [Code C P] [DecidableEq Ty]

/-- A fact of a frame, read with the frames below it, and what each step
of a realized run needs to keep it. `At` reads a frame at its point, `Wait`
a waiting frame at its own point, `Closed` a frame that reads no holding, and
`Gone` an activation a self-tail transfer replaced with a frame, while the
strand owes its end. -/
structure Tracking (R : SeqRun C P Ty) (K : Machine P → Prop) where
  At : Store → History → List ObjId → Frame P → List (Frame P) → Prop
  Wait : Store → History → List ObjId → Frame P → List (Frame P) → Prop
  Closed : Frame P → Prop
  keep : ∀ {u : Store} {t : History} {v : Store} {t' : History} {h : List ObjId} {g : Frame P}
      {rest : List (Frame P)}, (∀ x ∈ g :: rest, Holds u t v t' x.act) →
    At u t h g rest → At v t' h g rest
  keepWait : ∀ {u : Store} {t : History} {v : Store} {t' : History} {h : List ObjId} {g : Frame P}
      {rest : List (Frame P)}, (∀ x ∈ g :: rest, Holds u t v t' x.act) →
    Wait u t h g rest → Wait v t' h g rest
  children : ∀ {u : Store} {t : History} {h : List ObjId} {g : Frame P} {rest : List (Frame P)}
      (c : List StrandId), At u t h g rest → At u t h { g with children := c } rest
  childrenWait : ∀ {u : Store} {t : History} {h : List ObjId} {g : Frame P} {rest : List (Frame P)}
      (c : List StrandId), Wait u t h g rest → Wait u t h { g with children := c } rest
  /-- A fact reads the point of its frame through the node alone. -/
  move : ∀ {u : Store} {t : History} {h : List ObjId} {g : Frame P} {rest : List (Frame P)} {fn j : Nat}
      (p : P) (o : StrandId), R.nodeOf g.point = some (fn, j) → R.nodeOf p = some (fn, j) →
    At u t h g rest → At u t h { g with point := p, origin := o } rest
  reheld : ∀ {u : Store} {t : History} {h : List ObjId} {g : Frame P} {rest : List (Frame P)}
      (h' : List ObjId), Closed g → (∀ x ∈ rest, Closed x) → At u t h g rest → At u t h' g rest
  closed : ∀ {N : Machine P} {sid : StrandId} {y : Strand P}, R.ReachedOver False K N → N.ended = none →
    N.strand? sid = some y → (y.holding = [] ∨ ∃ o hd seen p, y.mode = .atomic o hd seen p) →
    ∀ g ∈ y.frames, Closed g
  initial : R.ReachedOver False K (Machine.start R.code) → At (Machine.start R.code).store (Machine.start R.code).trace []
    { point := Code.entry R.code, act := (Code.entryStart R.code).act, origin := [] } []
  landing : ∀ {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} {callers : List (Frame P)}
      {u : Store} {es : List RowEvent} {ctl : Control P},
    R.ReachedWith K m → R.Running m s st f → st.frames = f :: callers →
    R.result m st f = .ok u es ctl → (∀ o hd n, ctl = .atomicBegin o hd n → st.holding = []) →
    At m.store m.trace st.holding f callers →
    Lands At Wait u (m.afterRow s u es).trace st.holding f callers ctl
  call : ∀ {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} {callers : List (Frame P)}
      {u : Store} {es : List RowEvent} {entry n : P} {args : List (String × Held)} {dests : List Place}
      {N : Machine P},
    R.ReachedWith K m → R.Running m s st f → st.frames = f :: callers →
    R.result m st f = .ok u es (.call entry args dests n) → At m.store m.trace st.holding f callers →
    R.ReachedOver False K N → N.store = bindArgs u (f.origin, (m.counts f.origin).acts) args →
    Passed N.trace (f.origin, (m.counts f.origin).acts) args →
    (∀ x ∈ f :: callers, Quiet x.act (m.afterRow s u es).trace N.trace) →
    At N.store N.trace st.holding
      { point := entry, act := (f.origin, (m.counts f.origin).acts), dests, origin := f.origin }
      ({ f with point := n } :: callers)
  start : ∀ {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} {callers : List (Frame P)}
      {u : Store} {es : List RowEvent} {entry n : P} {args : List (String × Held)} {dest : Option Place}
      {walk : Option (Owned → List ObjId)} {N : Machine P},
    R.ReachedWith K m → R.Running m s st f → st.frames = f :: callers →
    R.result m st f = .ok u es (.start entry args dest n walk) → At m.store m.trace st.holding f callers →
    R.ReachedOver False K N → N.store = bindArgs u (f.origin ++ [(m.counts f.origin).started], 0) args →
    Passed N.trace (f.origin ++ [(m.counts f.origin).started], 0) args →
    At N.store N.trace []
      { point := entry, act := (f.origin ++ [(m.counts f.origin).started], 0),
        origin := f.origin ++ [(m.counts f.origin).started] } []

  tail : ∀ {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} {callers : List (Frame P)}
      {u : Store} {es : List RowEvent} {entry : P} {args : List (String × Held)}
      {rel : List (Place × (Owned → List ObjId))} {N : Machine P},
    R.ReachedWith K m → R.Running m s st f → st.frames = f :: callers →
    R.result m st f = .ok u es (.tail entry args rel) → At m.store m.trace st.holding f callers →
    R.ReachedOver False K N → N.store = bindArgs u (f.origin, (m.counts f.origin).acts) args →
    Passed N.trace (f.origin, (m.counts f.origin).acts) args →
    (∀ g ∈ callers, Holds m.store m.trace N.store N.trace g.act) →
    At N.store N.trace st.holding
      { point := entry, act := (f.origin, (m.counts f.origin).acts), dests := f.dests, origin := f.origin }
      callers
  Gone : Store → History → ActId → Frame P → Prop := fun _ _ _ _ => True
  keepGone : ∀ {u : Store} {t : History} {v : Store} {t' : History} {a : ActId} {g : Frame P},
    Holds u t v t' a → Gone u t a g → Gone v t' a g := by intros; trivial
  replaced : ∀ {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} {callers : List (Frame P)}
      {u : Store} {es : List RowEvent} {entry : P} {args : List (String × Held)}
      {rel : List (Place × (Owned → List ObjId))},
    R.ReachedWith K m → R.Running m s st f → st.frames = f :: callers →
    R.result m st f = .ok u es (.tail entry args rel) → At m.store m.trace st.holding f callers →
    Gone u (m.afterRow s u es).trace f.act
      { point := entry, act := (f.origin, (m.counts f.origin).acts), dests := f.dests,
        origin := f.origin } := by intros; trivial

variable {R : SeqRun C P Ty} {K : Machine P → Prop} (T : Tracking R K)

/-! ## The frames of a strand -/

/-- Every frame of a strand belongs to it and has the fact, read with the
frames below it. -/
def Stack (u : Store) (t : History) (h : List ObjId) (s : StrandId) : List (Frame P) → Prop
  | [] => True
  | g :: rest => (R.order.home g.act.1 = s ∧ R.order.home g.origin = s ∧ T.At u t h g rest) ∧ Stack u t h s rest

/-- The top frame of a waiting strand, read at its own point. -/
def WaitTop (u : Store) (t : History) (h : List ObjId) : List (Frame P) → Prop
  | [] => True
  | g :: rest => T.Wait u t h g rest

/-- The frames of a strand that waits, with the top one at the point where
the strand resumes. -/
def resume (p : P) : List (Frame P) → List (Frame P)
  | [] => []
  | g :: rest => { g with point := p } :: rest

/-- A strand whose row has run has the fact at the point where it goes on:
its frames while it runs, and while it waits on the host, without queued work,
since its running frame stands there already; while it waits at a join or an atomic statement,
without queued work, the resumed frames, with the holding it will have, and
its top frame at its own point. -/
def Ready (u : Store) (t : History) (st : Strand P) : Prop :=
  match st.mode with
  | .run => Stack T u t st.holding st.id st.frames
  | .joining _ _ p =>
    st.pending = [] ∧ Stack T u t st.holding st.id (resume p st.frames) ∧ WaitTop T u t st.holding st.frames
  | .atomic o hd _ p =>
    st.pending = [] ∧ Stack T u t (hd.held o) st.id (resume p st.frames) ∧ WaitTop T u t [] st.frames
  | .host .. => st.pending = [] ∧ Stack T u t st.holding st.id st.frames

/-- Each activation the strand owes the end of, while it has a frame, is one of
its own that its first frame replaced. -/
def Owing (u : Store) (t : History) (st : Strand P) : Prop :=
  ∀ a g rest, Pending.drop a ∈ st.pending → st.frames = g :: rest → R.order.home a.1 = st.id ∧ T.Gone u t a g

/-- What holds of a strand between its steps. -/
def Tracked (u : Store) (t : History) (st : Strand P) : Prop := Ready T u t st ∧ Owing T u t st

def All (u : Store) (t : History) (xs : List (Strand P)) :=
  ∀ y ∈ xs, Tracked T u t y

/-- The strand that took the step will be replaced in the list. -/
def Others (u : Store) (t : History) (xs : List (Strand P)) (s : StrandId) :=
  ∀ y ∈ xs, y.id ≠ s → Tracked T u t y

variable {T} {s : StrandId} {fs : List (Frame P)} {f : Frame P} {xs : List (Strand P)}
  {st : Strand P} {e : List Effect} {u v : Store} {t t' : History} {h : List ObjId}

theorem Stack.ids (k : Stack T u t h s fs) : ∀ g ∈ fs, R.order.home g.act.1 = s := by
  induction fs with
  | nil => intro _ hg; cases hg
  | cons g rest ih =>
    simp only [Stack] at k
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact k.1.1
    · exact ih k.2 x hx

/-- Every frame of a strand has the fact, read with some frames below it. -/
theorem Stack.mem (k : Stack T u t h s fs) : ∀ g ∈ fs, ∃ rest, T.At u t h g rest := by
  induction fs with
  | nil => intro _ hg; cases hg
  | cons g rest ih =>
    simp only [Stack] at k
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨rest, k.1.2.2⟩
    · exact ih k.2 x hx

theorem Stack.keep (k : Stack T u t h s fs)
    (hk : ∀ x ∈ fs, R.order.home x.act.1 = s → Holds u t v t' x.act) :
    Stack T v t' h s fs := by
  have ids := k.ids
  induction fs with
  | nil => trivial
  | cons g rest ih =>
    simp only [Stack] at k ⊢
    obtain ⟨⟨id, origin, at_g⟩, tail⟩ := k
    refine ⟨⟨id, origin, T.keep (fun x hx => hk x hx (ids x hx)) at_g⟩, ?_⟩
    exact ih tail (fun x hx => hk x (List.mem_cons_of_mem g hx)) (fun x hx => ids x (List.mem_cons_of_mem g hx))

theorem Stack.reheld (k : Stack T u t h s fs) (h' : List ObjId) (closed : ∀ g ∈ fs, T.Closed g) :
    Stack T u t h' s fs := by
  induction fs with
  | nil => trivial
  | cons g rest ih =>
    simp only [Stack] at k ⊢
    obtain ⟨⟨id, origin, at_g⟩, tail⟩ := k
    exact ⟨⟨id, origin, T.reheld h' (closed g List.mem_cons_self)
        (fun x hx => closed x (List.mem_cons_of_mem g hx)) at_g⟩,
      ih tail fun x hx => closed x (List.mem_cons_of_mem g hx)⟩

theorem WaitTop.keep (k : WaitTop T u t h fs) (ids : ∀ x ∈ fs, R.order.home x.act.1 = s)
    (hk : ∀ a : ActId, R.order.home a.1 = s → fs ≠ [] → Holds u t v t' a) : WaitTop T v t' h fs := by
  cases fs with
  | nil => trivial
  | cons g rest =>
    simp only [WaitTop] at k ⊢
    exact T.keepWait (fun x hx => hk x.act (ids x hx) (List.cons_ne_nil g rest)) k

theorem resume_ids {p : P} (k : Stack T u t h s (resume p fs)) : ∀ x ∈ fs, R.order.home x.act.1 = s := by
  cases fs with
  | nil => intro _ hx; cases hx
  | cons g rest =>
    intro x hx
    have ids := k.ids
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ids { x with point := p } List.mem_cons_self
    · exact ids x (List.mem_cons_of_mem _ hx)

theorem Ready.run (mode : st.mode = .run) (k : Stack T u t st.holding st.id st.frames) :
    Ready T u t st := by
  simpa only [Ready, mode] using k

theorem Ready.running (k : Ready T u t st) (mode : st.mode = .run) :
    Stack T u t st.holding st.id st.frames := by
  simpa only [Ready, mode] using k

theorem Ready.pending (k : Ready T u t st) (nonempty : st.pending ≠ []) : st.mode = .run := by
  unfold Ready at k
  cases mode : st.mode <;> simp [mode, nonempty] at k ⊢

theorem Ready.keep (k : Ready T u t st)
    (hk : ∀ a : ActId, R.order.home a.1 = st.id → st.frames ≠ [] →
      Holds u t v t' a) :
    Ready T v t' st := by
  have busy {p : P} {g : Frame P} (hg : g ∈ resume p st.frames) : st.frames ≠ [] := by
    intro none_
    rw [none_] at hg
    cases hg
  unfold Ready at *
  cases mode : st.mode with
  | run =>
    simp only [mode] at k ⊢
    exact k.keep fun x hx id => hk x.act id (List.ne_nil_of_mem hx)
  | joining ids cells p =>
    simp only [mode] at k ⊢
    exact ⟨k.1, k.2.1.keep fun x hx id => hk x.act id (busy hx), k.2.2.keep (resume_ids k.2.1) hk⟩
  | atomic o hd seen p =>
    simp only [mode] at k ⊢
    exact ⟨k.1, k.2.1.keep fun x hx id => hk x.act id (busy hx), k.2.2.keep (resume_ids k.2.1) hk⟩
  | host k' dest writes p produced =>
    simp only [mode] at k ⊢
    exact ⟨k.1, k.2.keep fun x hx id => hk x.act id (List.ne_nil_of_mem hx)⟩

theorem Owing.none_ (h : ∀ a, Pending.drop a ∉ st.pending) : Owing T u t st :=
  fun a _ _ mem _ => (h a mem).elim

theorem Owing.empty (h : st.pending = []) : Owing T u t st :=
  .none_ fun a mem => by rw [h] at mem; cases mem

theorem Tracked.keep (k : Tracked T u t st)
    (hk : ∀ a : ActId, R.order.home a.1 = st.id → st.frames ≠ [] → Holds u t v t' a) : Tracked T v t' st :=
  ⟨k.1.keep hk, fun a g rest mem frames =>
    have ⟨own, gone⟩ := k.2 a g rest mem frames
    ⟨own, T.keepGone (hk a own (by rw [frames]; exact List.cons_ne_nil g rest)) gone⟩⟩

/-- Every frame of a strand belongs to it, wherever the strand is. -/
theorem Ready.ids (k : Ready T u t st) : ∀ g ∈ st.frames, R.order.home g.act.1 = st.id := by
  unfold Ready at k
  cases mode : st.mode with
  | run => simp only [mode] at k; exact k.ids
  | joining ids cells p => simp only [mode] at k; exact resume_ids k.2.1
  | atomic o hd seen p => simp only [mode] at k; exact resume_ids k.2.1
  | host k' dest writes p produced => simp only [mode] at k; exact k.2.ids

theorem All.others (k : All T u t xs) (s : StrandId) : Others T u t xs s :=
  fun y mem _ => k y mem

theorem All.keep (k : All T u t xs) (hk : ∀ a, Holds u t v t' a) : All T v t' xs :=
  fun y mem => (k y mem).keep fun a _ _ => hk a

theorem Others.keep (k : Others T u t xs s)
    (hk : ∀ y ∈ xs, y.id ≠ s → ∀ a : ActId, R.order.home a.1 = y.id → y.frames ≠ [] → Holds u t v t' a) :
    Others T v t' xs s :=
  fun y mem ne => (k y mem ne).keep (hk y mem ne)

theorem Others.set (k : Others T u t xs s) (same : st.id = s) (now : Tracked T u t st) :
    All T u t (setL xs st) := by
  intro y mem
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp mem
  change Tracked T u t (if z.id == st.id then st else z)
  split
  · exact now
  · rename_i no
    exact k z hz (fun eq => no (beq_iff_eq.mpr (eq.trans same.symm)))

theorem Others.start (k : Others T u t xs s) (new : Tracked T u t st) :
    Others T u t (xs ++ [st]) s := by
  intro z mem ne
  rcases List.mem_append.mp mem with old | born
  · exact k z old ne
  · obtain rfl := List.mem_singleton.mp born
    exact new

/-! ## The steps -/

private theorem installed (x : Machine P) (y : Strand P) : (x.setStrand y).store = x.store := rfl

private theorem counts_store (x : Machine P) (id : StrandId) (c : Counts) :
    (x.setCounts id c).store = x.store := rfl

private theorem emit_end (x : Machine P) (id : StrandId) (ks : List EvKind) :
    (x.emit id ks).ended = x.ended := by
  unfold Machine.emit
  split <;> rfl

private theorem commit_store (x : Machine P) (e : List Effect) : (commit x e).store = x.store := rfl

/-- The strand a step installs, at the machine the step commits. -/
private theorem installed_at {x : Machine P} {e : List Effect} {z y : Strand P} {i : StrandId}
    {ys : List (Strand P)} (hx : x.strands = ys) (found : strandAt ys i = some y) (same : y.id = z.id) :
    (commit (x.setStrand z) e).strand? i = some z := by
  show strandAt (setL x.strands z) i = some z
  rw [hx]
  exact strandAt_setL_self found same

private theorem returned {env : Env} {r : List Owned} {accs : List Access} {eff : List Effect}
    (old : Others T m.store m.trace m.strands st.id) (mode : st.mode = .run) (empty : st.pending = [])
    (below : Stack T m.store m.trace st.holding st.id fs)
    (hc : applyControl env m st f fs (.ret r) accs eff = .next n e) (live : n.ended = none) :
    All T n.store n.trace n.strands := by
  have k := kept_of (StackOrder.ret_filled hc) (ret_silent hc)
  have rest := old.keep fun _ _ _ a _ _ => k a
  have tail := below.keep fun x _ _ => k x.act
  have owing {w : Store} {t : History} : Owing T w t { st with frames := fs } := .empty empty
  cases fs <;> simp only [applyControl] at hc
  all_goals
    repeat' split at hc
    all_goals first
      | (cases hc; done)
      | (cases hc; rw [emit_end] at live; cases live)
      | (cases hc; rw [setStrand_strands]; exact rest.set rfl ⟨Ready.run mode tail, owing⟩)
      | (cases hc; rw [setStrand_strands, Machine.lastReturn_strands]
         exact rest.set rfl ⟨Ready.run mode tail, owing⟩)
      | (rename_i hw; have same := lifecycleWrite_strands hw
         cases hc
         rw [setStrand_strands, same]
         exact rest.set rfl ⟨Ready.run mode tail, fun _ _ _ _ frames => nomatch frames⟩)
      | (rename_i hw; have same := writePairs_strands hw
         cases hc
         simp only [setStrand_strands, same, Machine.dropActivation, Machine.dropActivations,
           Machine.emit_strands]
         exact rest.set rfl ⟨Ready.run mode tail, owing⟩)

/-- The control of a row whose frame `f` has the fact, at the machine just
after the row. A call, a self-tail transfer or a start gives the fact at the new
frame through `enter`, `replace` and `born`. -/
private theorem control {env : Env} {ctl : Control P} {accs : List Access} {eff : List Effect}
    {y : Strand P}
    (old : Others T m.store m.trace m.strands st.id)
    (mode : st.mode = .run) (empty : st.pending = []) (stack : st.frames = f :: fs)
    (id : R.order.home f.act.1 = st.id) (origin : R.order.home f.origin = st.id)
      (below : Stack T m.store m.trace st.holding st.id fs)
    (land : Lands T.At T.Wait m.store m.trace st.holding f fs ctl)
    (fresh : ∀ g ∈ f :: fs, g.act ≠ (f.origin, (m.counts f.origin).acts))
    (unborn : ∀ z ∈ m.strands, z.id ≠ f.origin ++ [(m.counts f.origin).started])
    (uncalled : Unrecorded m.trace (f.origin, (m.counts f.origin).acts))
    (unstarted : Unrecorded m.trace (f.origin ++ [(m.counts f.origin).started], 0))
    (enter : ∀ entry args dests p (N : Machine P), ctl = .call entry args dests p → R.ReachedOver False K N →
      N.store = bindArgs m.store (f.origin, (m.counts f.origin).acts) args →
      Passed N.trace (f.origin, (m.counts f.origin).acts) args →
      (∀ x ∈ f :: fs, Quiet x.act m.trace N.trace) →
      T.At N.store N.trace st.holding
        { point := entry, act := (f.origin, (m.counts f.origin).acts), dests, origin := f.origin }
        ({ f with point := p } :: fs))
    (replace : ∀ entry args rel, ctl = .tail entry args rel →
      T.Gone m.store m.trace f.act
        { point := entry, act := (f.origin, (m.counts f.origin).acts), dests := f.dests, origin := f.origin } ∧
      ∀ N : Machine P, R.ReachedOver False K N →
        N.store = bindArgs m.store (f.origin, (m.counts f.origin).acts) args →
        Passed N.trace (f.origin, (m.counts f.origin).acts) args →
        (∀ g ∈ fs, Holds m.store m.trace N.store N.trace g.act) →
        T.At N.store N.trace st.holding
          { point := entry, act := (f.origin, (m.counts f.origin).acts), dests := f.dests, origin := f.origin } fs)
    (born : ∀ entry args dest p walk (N : Machine P), ctl = .start entry args dest p walk → R.ReachedOver False K N →
      N.store = bindArgs m.store (f.origin ++ [(m.counts f.origin).started], 0) args →
      Passed N.trace (f.origin ++ [(m.counts f.origin).started], 0) args →
      T.At N.store N.trace []
        { point := entry, act := (f.origin ++ [(m.counts f.origin).started], 0),
          origin := f.origin ++ [(m.counts f.origin).started] } [])
    (found : strandAt m.strands st.id = some y) (yid : y.id = st.id)
    (vals : HostCalls.supplied env m f.origin ctl)
    (hc : applyControl env m st f fs ctl accs eff = .next n e)
    (after : R.ReachedOver False K (commit n e)) (live : n.ended = none) :
    All T n.store n.trace n.strands := by
  have goes (p : P) (k : T.At m.store m.trace st.holding { f with point := p } fs) :
      Stack T m.store m.trace st.holding st.id ({ f with point := p } :: fs) :=
    ⟨⟨id, origin, k⟩, below⟩
  have owing {w : Store} {t : History} {y : Strand P} (same : y.pending = st.pending) : Owing T w t y :=
    .empty (same.trans empty)
  have below_of (g : Frame P) (hg : g ∈ fs) : g ∈ st.frames := by
    rw [stack]
    exact List.mem_cons_of_mem f hg
  cases ctl
  case goto p =>
    simp only [applyControl] at hc
    cases hc
    rw [setStrand_strands]
    exact old.set rfl ⟨Ready.run mode (goes p land), owing rfl⟩
  case scopeExit ends rel p =>
    simp only [applyControl] at hc
    split at hc
    · cases hc
      rw [installed, installed_trace, setStrand_strands]
      have owed : ∀ a, Pending.drop a ∉ st.pending ++ (rel.map fun (p, w) => (st.reached p, w)).map
          (fun (p, w) => Pending.release p w) := by simp [empty]
      split
      · exact old.set rfl ⟨Ready.run mode (goes p land), .none_ owed⟩
      · rw [Machine.emit_store, Machine.emit_strands]
        have k := kept_same rfl (emit_silent (x := m) (by rfl) st.id [.scopeEnd (ends.map (Root.binding f.act))] (by simp))
          (u := m.store)
        exact (old.keep fun _ _ _ a _ _ => k a).set rfl
          ⟨Ready.run mode ((goes p land).keep fun x _ _ => k x.act), .none_ owed⟩
    · cases hc
  case ret => exact returned old mode empty below hc live
  case call entry args dests p =>
    simp only [applyControl] at hc
    cases hc
    have passed : Passed ((({ m with
          store := bindArgs m.store (f.origin, (m.counts f.origin).acts) args } : Machine P).emit st.id
        (bindEvents (f.origin, (m.counts f.origin).acts) args))).trace
        (f.origin, (m.counts f.origin).acts) args :=
      bind_passed (by rfl) st.id _ args [] (by simp) uncalled
    have new := enter entry args dests p _ rfl after (by
      rw [commit_store, installed, counts_store, Machine.emit_store]) passed
      (fun x hx => bind_quiet (by rfl) st.id _ args [] (by simp) (fresh x hx))
    rw [commit_store, installed, counts_store, Machine.emit_store] at new
    let g : Frame P :=
      { point := entry, act := (f.origin, (m.counts f.origin).acts), dests, origin := f.origin }
    have k : ∀ a, a ≠ g.act → Holds m.store m.trace (bindArgs m.store g.act args)
        ((({ m with store := bindArgs m.store g.act args } : Machine P).emit st.id
          (bindEvents g.act args))).trace a :=
      fun a ne => ⟨Keeps.bind a ne, bind_quiet (by rfl) st.id g.act args [] (by simp) ne⟩
    have mine : ∀ x ∈ { f with point := p } :: fs, R.order.home x.act.1 = st.id → x.act ≠ g.act := by
      intro x hx _
      rcases List.mem_cons.mp hx with rfl | hx
      · exact fresh f List.mem_cons_self
      · exact fresh x (List.mem_cons_of_mem f hx)
    have frames : Stack T _ _ st.holding st.id (g :: { f with point := p } :: fs) :=
      ⟨⟨origin, origin, new⟩, (goes p land).keep fun x hx id => k x.act (mine x hx id)⟩
    simp only [installed, installed_trace, counts_store, counts_trace, Machine.emit_store,
      setStrand_strands, setCounts_strands, Machine.emit_strands]
    exact (old.keep (fun z _ ne a ha _ => k a fun eq =>
      ne (ha.symm.trans ((congrArg (R.order.home ·.1) eq).trans origin)))).set rfl ⟨Ready.run mode frames, owing rfl⟩
  case tail entry args rel =>
    have installed_strands := tail_strands hc
    obtain ⟨gone, replace⟩ := replace entry args rel rfl
    simp only [applyControl] at hc
    split at hc
    · cases hc
    split at hc
    · cases hc
    cases hc
    let g : Frame P :=
      { point := entry, act := (f.origin, (m.counts f.origin).acts), dests := f.dests, origin := f.origin }
    have passed : Passed ((({ m with store := bindArgs m.store g.act args } : Machine P).emit st.id
        (bindEvents g.act args))).trace g.act args :=
      bind_passed (by rfl) st.id _ args [] (by simp) uncalled
    have k : ∀ a, a ≠ g.act → Holds m.store m.trace (bindArgs m.store g.act args)
        ((({ m with store := bindArgs m.store g.act args } : Machine P).emit st.id
          (bindEvents g.act args))).trace a :=
      fun a ne => ⟨Keeps.bind a ne, bind_quiet (by rfl) st.id g.act args [] (by simp) ne⟩
    have new := replace _ after (by
      rw [commit_store, installed, counts_store, Machine.emit_store]) passed (fun x hx => by
        rw [commit_store, installed, counts_store, Machine.emit_store]
        exact k x.act (fresh x (List.mem_cons_of_mem f hx)))
    rw [commit_store, installed, counts_store, Machine.emit_store] at new
    have frames : Stack T _ _ st.holding st.id (g :: fs) :=
      ⟨⟨origin, origin, new⟩, below.keep fun x hx _ => k x.act (fresh x (List.mem_cons_of_mem f hx))⟩
    rw [installed_strands, installed, installed_trace, counts_store, counts_trace, Machine.emit_store]
    refine (old.keep (fun z _ ne a ha _ => k a fun eq =>
      ne (ha.symm.trans ((congrArg (R.order.home ·.1) eq).trans origin)))).set rfl ⟨Ready.run mode frames, ?_⟩
    intro a g' rest mem eq
    obtain ⟨rfl, _⟩ := List.cons.inj eq
    have only : a = f.act := by simpa [empty] using mem
    rw [only]
    exact ⟨id, T.keepGone (k f.act (fresh f List.mem_cons_self)) gone⟩
  case start entry args dest p walk =>
    have started := hc
    simp only [applyControl] at hc
    cases hc
    let child := f.origin ++ [(m.counts f.origin).started]
    let g : Frame P := { point := entry, act := (child, 0), origin := child }
    let z : Strand P := { id := child, frames := [g], resultTo := dest, resultRelease := walk }
    have passed : Passed ((({ m with store := bindArgs m.store g.act args, strands := m.strands ++ [z] } :
        Machine P).setCounts f.origin
          { m.counts f.origin with started := (m.counts f.origin).started + 1 }).emit st.id
          (.start child :: bindEvents g.act args)).trace g.act args :=
      bind_passed (by rfl) st.id g.act args [.start child] (by simp) unstarted
    have new := born entry args dest p walk _ rfl after (by
      rw [commit_store, installed, Machine.emit_store, counts_store]) passed
    rw [commit_store, installed, Machine.emit_store, counts_store] at new
    have k : ∀ a, a ≠ g.act → Holds m.store m.trace (bindArgs m.store g.act args)
        ((({ m with store := bindArgs m.store g.act args, strands := m.strands ++ [z] } : Machine P).setCounts
          f.origin { m.counts f.origin with started := (m.counts f.origin).started + 1 }).emit st.id
          (.start child :: bindEvents g.act args)).trace a :=
      fun a ne => ⟨Keeps.bind a ne, bind_quiet (by rfl) st.id g.act args [.start child] (by simp) ne⟩
    have own : R.order.home child = child := started_home started fun _ => after.2.2.1.home
    have born' : Tracked T _ _ z := ⟨Ready.run rfl ⟨⟨own, own, new⟩, trivial⟩, .empty rfl⟩
    have mine : ∀ x ∈ { f with point := p, children := f.children ++ [child] } :: fs,
        R.order.home x.act.1 = st.id → x.act ≠ g.act := by
      intro x _ same eq
      exact unborn y (strandAt_some found).1
        (yid.trans (same.symm.trans ((congrArg (R.order.home ·.1) eq).trans own)))
    have top := T.children (f.children ++ [child]) land
    have frames : Stack T _ _ st.holding st.id
        ({ f with point := p, children := f.children ++ [child] } :: fs) :=
      (show Stack T m.store m.trace st.holding st.id
        ({ f with point := p, children := f.children ++ [child] } :: fs) from
        ⟨⟨id, origin, top⟩, below⟩).keep fun x hx id => k x.act (mine x hx id)
    simp only [installed, installed_trace, counts_store, Machine.emit_store,
      setStrand_strands, setCounts_strands, Machine.emit_strands]
    exact ((old.keep (fun w hw _ a ha _ => k a fun eq =>
      unborn w hw (ha.symm.trans ((congrArg (R.order.home ·.1) eq).trans own)))).start born').set rfl
        ⟨Ready.run mode frames, owing rfl⟩
  case join p =>
    simp only [applyControl] at hc
    cases hc
    rw [setStrand_strands]
    refine old.set rfl ?_
    exact ⟨⟨empty, ⟨⟨id, origin, T.children [] land.1⟩, below⟩, T.childrenWait [] land.2⟩, owing rfl⟩
  case joinOne dest p =>
    simp only [applyControl] at hc
    split at hc
    · rename_i i hi
      cases hc
      rw [setStrand_strands]
      refine old.set rfl ?_
      exact ⟨⟨empty, ⟨⟨id, origin, T.children _ land.1⟩, below⟩, T.childrenWait _ land.2⟩, owing rfl⟩
    · cases hc
  case create kind walk value dest p =>
    simp only [applyControl] at hc
    split at hc
    · rename_i y hy
      cases hc
      have steps : StackOrder.Filled [] m.store y.store :=
        .put (.put .refl (Store.put_root _ _ _) rfl) (create_ok_store hy) rfl
      have k := kept_of steps (created_silent hy)
      rw [installed, installed_trace, counts_store, counts_trace, setStrand_strands, setCounts_strands,
        create_strands hy]
      exact (old.keep fun _ _ _ a _ _ => k a).set rfl
        ⟨Ready.run mode ((goes p land).keep fun x _ _ => k x.act), owing rfl⟩
    · cases hc
  case share o dest p =>
    simp only [applyControl] at hc
    split at hc
    · rename_i y hy
      cases hc
      have k := fun a => kept_of (StackOrder.Filled.share (over := []) .refl hy) (shared_silent hy) a
      rw [installed, installed_trace, setStrand_strands, OwnStep.share_strands hy]
      exact (old.keep fun _ _ _ a _ _ => k a).set rfl
        ⟨Ready.run mode ((goes p land).keep fun x _ _ => k x.act), owing rfl⟩
    · cases hc
  case close handle dest p =>
    simp only [applyControl] at hc
    split at hc
    · rename_i y ys hy
      cases hc
      have k := fun a => holds_of (Keeps.plain (StackOrder.Plain.close .refl hy)) (closed_silent hy) a
      rw [installed, installed_trace, setStrand_strands, OwnStep.close_strands hy]
      have none_ : ∀ a, Pending.drop a ∉ ys ++ st.pending := by
        rw [empty, List.append_nil]
        exact ReplaySteps.close_noDrop hy
      exact (old.keep fun _ _ _ a _ _ => k a).set rfl
        ⟨Ready.run mode ((goes p land).keep fun x _ _ => k x.act), .none_ none_⟩
    · cases hc
  case atomicBegin o hd p =>
    simp only [applyControl] at hc
    split at hc
    · cases hc
    · split at hc
      · rename_i y' hy
        cases hc
        have closed := T.closed after live (installed_at (OwnStep.begins_strands hy) found (by exact yid))
          (by exact Or.inr ⟨_, _, _, _, rfl⟩)
        have k := kept_same (StackOrder.begins_store hy) (begins_silent hy)
        rw [installed, installed_trace, setStrand_strands, OwnStep.begins_strands hy]
        refine (old.keep fun _ _ _ a _ _ => k a).set rfl ⟨?_, owing rfl⟩
        simp only [Ready, stack, resume, WaitTop]
        refine ⟨empty, ⟨⟨id, origin, T.keep (fun x _ => k x.act) land.1⟩, ?_⟩,
          T.keepWait (fun x _ => k x.act) land.2⟩
        exact (below.keep fun x _ _ => k x.act).reheld (hd.held o) fun g hg => closed g (below_of g hg)
      · cases hc
  case atomicEnd p =>
    simp only [applyControl] at hc
    split at hc
    · rename_i y' ys hy
      cases hc
      have closed := T.closed after live (installed_at (OwnStep.complete_strands _ hy) found (by exact yid))
        (by exact Or.inl rfl)
      have k := kept_same (StackOrder.complete_store _ hy) (complete_silent hy)
      rw [installed, installed_trace, setStrand_strands, OwnStep.complete_strands _ hy]
      have none_ : ∀ a, Pending.drop a ∉ ys ++ st.pending := by
        rw [empty, List.append_nil]
        exact ReplaySteps.complete_noDrop _ hy
      refine (old.keep fun _ _ _ a _ _ => k a).set rfl ⟨Ready.run mode ?_, .none_ none_⟩
      refine ⟨⟨id, origin, T.keep (fun x _ => k x.act) land⟩, ?_⟩
      exact (below.keep fun x _ _ => k x.act).reheld [] fun g hg =>
        closed g (List.mem_cons_of_mem _ hg)
    · cases hc
  case input dest p =>
    obtain ⟨steps, quiet⟩ := input_step vals hc
    have k := kept_of steps quiet
    rw [ctlInput_strands hc]
    exact (old.keep fun _ _ _ a _ _ => k a).set rfl
      ⟨Ready.run mode ((goes p land).keep fun x _ _ => k x.act), owing rfl⟩
  case host name args waits dest writes p =>
    obtain ⟨steps, quiet⟩ := host_step vals hc
    have k := kept_of steps quiet
    obtain ⟨mode', h2, now⟩ := ctlHost_strands hc
    rw [h2]
    refine (old.keep fun _ _ _ a _ _ => k a).set rfl ?_
    have frames := (goes p land).keep fun x _ _ => k x.act
    rcases now with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨Ready.run mode frames, owing rfl⟩
    · exact ⟨⟨empty, frames⟩, owing rfl⟩
  case endExecution => exact ((end_step hc).1 live).elim
  all_goals exact False.elim land

private theorem pending {p : Pending}
    (plain : ∀ o r y ys, endOfLife m st.id o r = .ok (y, ys) → StackOrder.Plain m.store y.store) (old : Others T m.store m.trace m.strands st.id)
    (mode : st.mode = .run) (frames : Stack T m.store m.trace st.holding st.id st.frames)
    (owing : Owing T m.store m.trace { st with pending := p :: st.pending })
    (due : Due R st.id st.frames (p :: st.pending))
    (step : pendingStep m st p = .next n e) : All T n.store n.trace n.strands := by
  have later {w : Store} {t : History} {ys : List Pending} (k : ∀ a, Holds m.store m.trace w t a)
      (none_ : ∀ a, Pending.drop a ∉ ys) : Owing T w t { st with pending := ys ++ st.pending } := by
    intro a g rest mem eq
    have ⟨own, gone⟩ := owing a g rest (.tail _ ((List.mem_append.mp mem).resolve_left (none_ a))) eq
    exact ⟨own, T.keepGone (k a) gone⟩
  cases p with
  | release q walk =>
    simp only [pendingStep] at step
    split at step
    · rename_i y ys hy
      cases step
      have k : ∀ a, Holds m.store m.trace y.store y.trace a := fun a =>
        holds_of (Keeps.plain (StackOrder.Plain.release .refl hy)) (release_silent hy) a
      rw [installed, installed_trace, setStrand_strands, release_strands hy]
      refine (old.keep fun _ _ _ a _ _ => k a).set rfl
        ⟨Ready.run mode (frames.keep fun x _ _ => k x.act), later k fun a mem => ?_⟩
      obtain ⟨_, _, eq⟩ := Hold.release_pend hy _ mem
      cases eq
    · cases step
  | endOfLife o recv =>
    simp only [pendingStep] at step
    split at step
    · rename_i y ys hy
      cases step
      have k : ∀ a, Holds m.store m.trace y.store y.trace a := fun a =>
        holds_of (Keeps.plain (plain _ _ _ _ hy)) (life_silent hy) a
      rw [installed, installed_trace, setStrand_strands, endOfLife_strands hy]
      refine (old.keep fun _ _ _ a _ _ => k a).set rfl
        ⟨Ready.run mode (frames.keep fun x _ _ => k x.act), later k fun a mem => ?_⟩
      obtain ⟨_, _, _, eq⟩ := Hold.endOfLife_pend hy _ mem
      cases eq
    · cases step
  | drop act =>
    simp only [pendingStep] at step
    split at step
    · cases step
    · cases step
      have last : st.pending = [] := (due 0 _ _ rfl).2.2
      have k := kept_of (over := [act]) (.drop (StackOrder.Filled.refl (s := m.store)) (List.mem_singleton_self act))
        (drop_silent m st.id act)
      rw [installed, installed_trace, Machine.dropActivation_store, Machine.emit_store,
        setStrand_strands, Machine.dropActivation_strands, Machine.emit_strands]
      exact (old.keep fun _ _ _ a _ _ => k a).set rfl
        ⟨Ready.run mode (frames.keep fun x _ _ => k x.act), .empty last⟩

/-- The binding events of a row are of bindings of its frame's activation. -/
theorem row_binds {es : List RowEvent} {ctl : Control P} (reach : R.ReachedWith K m)
    (run : R.Running m s st f) (res : R.result m st f = .ok u es ctl) :
    ∀ r ts b, RowEvent.refBind r ts b ∈ es → ∃ name, r = .binding f.act name := by
  exact (StackOrder.row_installs reach.1 run res).2

/-- The row's events make no binding of another activation. -/
theorem row_quiet {es : List RowEvent} {ctl : Control P} (reach : R.ReachedWith K m)
    (run : R.Running m s st f) (res : R.result m st f = .ok u es ctl) (id : StrandId)
    {a : ActId} (ne : a ≠ f.act) : Quiet a m.trace (m.afterRow id u es).trace := by
  rw [RowKept.trace_after _ (recording reach)]
  apply quiet_append
  intro k hk r ts b eq name same
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
  cases x with
  | access => cases eq
  | refBind r' ts' b' =>
    simp only [RowEvent.toEvKind, EvKind.refBind.injEq] at eq
    obtain ⟨rfl, rfl, rfl⟩ := eq
    obtain ⟨name', hn⟩ := row_binds reach run res _ _ _ hx
    rw [hn] at same
    exact ne (Root.binding.inj same).1.symm

/-- A row leaves every other activation as it was. -/
theorem row_holds {es : List RowEvent} {ctl : Control P} (reach : R.ReachedWith K m)
    (run : R.Running m s st f) (res : R.result m st f = .ok u es ctl) (id : StrandId)
    {a : ActId} (ne : a ≠ f.act) : Holds m.store m.trace u (m.afterRow id u es).trace a :=
  ⟨other_row reach run res ne, row_quiet reach run res id ne⟩

/-! ## The records of an activation not yet begun -/

private theorem pending_silent {p : Pending} (step : pendingStep m st p = .next n e) :
    Silent m.trace n.trace := by
  cases p with
  | release q walk =>
    simp only [pendingStep] at step
    split at step
    · rename_i hy
      cases step
      rw [installed_trace]
      exact release_silent hy
    · cases step
  | endOfLife o recv =>
    simp only [pendingStep] at step
    split at step
    · rename_i hy
      cases step
      rw [installed_trace]
      exact life_silent hy
    · cases step
  | drop act =>
    simp only [pendingStep] at step
    split at step
    · cases step
    · cases step
      rw [installed_trace]
      exact drop_silent m st.id act

/-- A control begins activation `a` with the arguments `args`: that of a call
or of a self-tail transfer, in the origin that runs the control, or that of a
context it starts. -/
def PassesTo (counts : StrandId → Counts) (origin : StrandId) (ctl : Control P) (a : ActId)
    (args : List (String × Held)) : Prop :=
  (∃ entry dests next, ctl = .call entry args dests next ∧ a = (origin, (counts origin).acts)) ∨
    (∃ entry dest next walk, ctl = .start entry args dest next walk ∧ a = (origin ++ [(counts origin).started], 0)) ∨
      ∃ entry rel, ctl = .tail entry args rel ∧ a = (origin, (counts origin).acts)

/-- The counts had not numbered an activation a control begins. -/
theorem PassesTo.fresh {origin : StrandId} {ctl : Control P} {a : ActId} {args : List (String × Held)}
    (begins : PassesTo m.counts origin ctl a args) : ¬ FrameStep.Allocated m a := by
  intro old
  rcases begins with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
  · exact Nat.lt_irrefl _ old.1
  · exact Nat.lt_irrefl _ (old.2 origin _ (List.prefix_refl _))
  · exact Nat.lt_irrefl _ old.1

/-- The control passes `args` to an activation it begins. -/
def Begins (ctl : Control P) (args : List (String × Held)) : Prop :=
  (∃ e ds p, ctl = .call e args ds p) ∨ (∃ e d p w, ctl = .start e args d p w) ∨
    ∃ e rel, ctl = .tail e args rel

/-- A control records no binding, or begins an activation and records only the
bindings of its arguments. -/
private theorem control_records {env : Env} {ctl : Control P} {accs : List Access} {eff : List Effect}
    (ok : (ctl.realizable || ctl.concurrent) = true) (vals : HostCalls.supplied env m f.origin ctl)
    (hc : applyControl env m st f fs ctl accs eff = .next n e) :
    Silent m.trace n.trace ∨ ∃ act args, PassesTo m.counts f.origin ctl act args ∧
      act ∈ n.store.acts ∧ (Unrecorded m.trace act → Passed n.trace act args) ∧
      (∀ a, a ≠ act → Quiet a m.trace n.trace) ∧ ∀ r i ts b, lastBind n.trace r = some (i, ts, b) →
        lastBind m.trace r = some (i, ts, b) ∨ ∃ z ∈ args, z.2.targets = some ts ∧ z.2.support = b := by
  cases ctl
  case goto =>
    simp only [applyControl] at hc
    cases hc
    exact .inl fun _ => rfl
  case scopeExit ends rel p =>
    simp only [applyControl] at hc
    split at hc
    · cases hc
      left
      rw [installed_trace]
      split
      · exact fun _ => rfl
      · exact emit_silent (by rfl) _ _ (by simp)
    · cases hc
  case ret => exact .inl (ret_silent hc)
  case call entry args dests p =>
    simp only [applyControl] at hc
    cases hc
    refine .inr ⟨(f.origin, (m.counts f.origin).acts), args, .inl ⟨_, _, _, rfl, rfl⟩, ?_, ?_, fun a ne => ?_,
      fun r i ts b last => ?_⟩
    · rw [installed, counts_store, Machine.emit_store]
      rw [PlaceFrame.bind_acts]
      exact List.mem_cons_self
    · rw [installed_trace, counts_trace]
      exact bind_passed (t := m.trace) (by rfl) _ _ args [] (by simp)
    · rw [installed_trace, counts_trace]
      exact bind_quiet (by rfl) _ _ args [] (by simp) ne
    · rw [installed_trace, counts_trace] at last
      exact bind_origin (by rfl) _ _ args [] (by simp) last
  case tail entry args rel =>
    simp only [applyControl] at hc
    split at hc
    · cases hc
    split at hc
    · cases hc
    cases hc
    refine .inr ⟨(f.origin, (m.counts f.origin).acts), args, .inr (.inr ⟨_, _, rfl, rfl⟩), ?_, ?_, fun a ne => ?_,
      fun r i ts b last => ?_⟩
    · rw [installed, counts_store, Machine.emit_store]
      rw [PlaceFrame.bind_acts]
      exact List.mem_cons_self
    · rw [installed_trace, counts_trace]
      exact bind_passed (t := m.trace) (by rfl) _ _ args [] (by simp)
    · rw [installed_trace, counts_trace]
      exact bind_quiet (by rfl) _ _ args [] (by simp) ne
    · rw [installed_trace, counts_trace] at last
      exact bind_origin (by rfl) _ _ args [] (by simp) last
  case start entry args dest p walk =>
    simp only [applyControl] at hc
    cases hc
    refine .inr ⟨(f.origin ++ [(m.counts f.origin).started], 0), args, .inr (.inl ⟨_, _, _, _, rfl, rfl⟩), ?_, ?_,
      fun a ne => ?_, fun r i ts b last => ?_⟩
    · rw [installed, Machine.emit_store, counts_store]
      rw [PlaceFrame.bind_acts]
      exact List.mem_cons_self
    · rw [installed_trace]
      exact bind_passed (t := m.trace) (by rfl) _ _ args [.start _] (by simp)
    · rw [installed_trace]
      exact bind_quiet (by rfl) _ _ args [.start _] (by simp) ne
    · rw [installed_trace] at last
      exact bind_origin (by rfl) _ _ args [.start _] (by simp) last
  case join =>
    simp only [applyControl] at hc
    cases hc
    exact .inl fun _ => rfl
  case joinOne =>
    simp only [applyControl] at hc
    split at hc
    · cases hc
      exact .inl fun _ => rfl
    · cases hc
  case create =>
    simp only [applyControl] at hc
    split at hc
    · rename_i hy
      cases hc
      rw [installed_trace, counts_trace]
      exact .inl (created_silent hy)
    · cases hc
  case share =>
    simp only [applyControl] at hc
    split at hc
    · rename_i hy
      cases hc
      rw [installed_trace]
      exact .inl (shared_silent hy)
    · cases hc
  case close =>
    simp only [applyControl] at hc
    split at hc
    · rename_i hy
      cases hc
      rw [installed_trace]
      exact .inl (closed_silent hy)
    · cases hc
  case atomicBegin =>
    simp only [applyControl] at hc
    split at hc
    · cases hc
    · split at hc
      · rename_i hy
        cases hc
        rw [installed_trace]
        exact .inl (begins_silent hy)
      · cases hc
  case atomicEnd =>
    simp only [applyControl] at hc
    split at hc
    · rename_i hy
      cases hc
      rw [installed_trace]
      exact .inl (complete_silent hy)
    · cases hc
  case input => exact .inl (input_step vals hc).2
  case host => exact .inl (host_step vals hc).2
  case endExecution => exact .inl (end_step hc).2
  all_goals simp [Control.realizable, Control.concurrent] at ok

/-- A control records bindings only of an activation it begins, and those are
of the arguments. -/
private theorem control_quiet {env : Env} {ctl : Control P} {accs : List Access} {eff : List Effect}
    (ok : (ctl.realizable || ctl.concurrent) = true) (vals : HostCalls.supplied env m f.origin ctl)
    (hc : applyControl env m st f fs ctl accs eff = .next n e) (a : ActId) :
    Quiet a m.trace n.trace ∨ a ∈ n.store.acts ∧ ∃ args, PassesTo m.counts f.origin ctl a args ∧
      (Unrecorded m.trace a → Passed n.trace a args) := by
  rcases control_records ok vals hc with silent | ⟨act, args, passes, begun, passed, others, _⟩
  · exact .inl (silent.quiet a)
  by_cases eq : a = act
  · subst a
    exact .inr ⟨begun, args, passes, passed⟩
  · exact .inl (others a eq)

/-- Delayed calls only announce the request here. The production
step checks its own values. Ordered launches have separate records. -/
private theorem allocated_control {env : Env} {a : ActId} {name : String}
    {ctl : Control P} {accs : List Access} {eff : List Effect}
    (allocated : FrameStep.Allocated m a)
    (received : ctl.receivesValue env m f.origin = true)
    (step : applyControl env m st f fs ctl accs eff = .next n e)
    (launch : ∀ ms cells next, ctl = .overlap ms cells next →
      lastBind n.trace (.binding a name) = lastBind m.trace (.binding a name)) :
    lastBind n.trace (.binding a name) = lastBind m.trace (.binding a name) := by
  have ordinary (ok : (ctl.realizable || ctl.concurrent) = true)
      (vals : HostCalls.supplied env m f.origin ctl) :
      lastBind n.trace (.binding a name) = lastBind m.trace (.binding a name) := by
    rcases control_quiet ok vals step a with quiet | ⟨_, args, passes, _⟩
    · exact quiet name
    exact (passes.fresh allocated).elim
  cases ctl
  case overlap => exact launch _ _ _ rfl
  case input => exact ordinary rfl (Option.isNone_iff_eq_none.mp received)
  case host fn args waits dest writes next =>
    cases waits with
    | false => exact ordinary rfl received
    | true =>
      simp only [applyControl, ↓reduceIte] at step
      split at step
      · cases step
      · cases step
        rw [installed_trace]
        exact emit_silent (by rfl) _ _ (by simp) _
  all_goals exact ordinary rfl trivial

/-- Events that do not bind a root leave its last binding. -/
private theorem last_absent {r : Root} {id origin : StrandId} {ks : List EvKind}
    (absent : ∀ ts b, EvKind.refBind r ts b ∉ ks) {t : History} :
    lastBind (appendEvents t id origin ks) r = lastBind t r := by
  induction ks generalizing t with
  | nil => simp
  | cons k ks ih =>
    rw [append_cons, ih fun ts b mem => absent ts b (List.mem_cons_of_mem _ mem), last_push]
    cases k with
    | refBind q ts base =>
      have ne : q ≠ r := fun eq => absent ts base (by rw [eq]; exact List.mem_cons_self)
      simp [ne]
    | _ => rfl

/-- A control can pass references to a fresh activation. For an
already allocated activation it suffices to inspect the row events. -/
theorem running_last {c : C} {env : Env} {a : ActId} {name : String}
    (record : m.record = true) (allocated : FrameStep.Allocated m a)
    (found : m.strand? s = some st) (due : st.pending = []) (runs : st.mode = .run)
    (step : stepStrand c env m s = .next n e)
    (row : ∀ g rest, st.frames = g :: rest → ∀ store events ctl,
      execRow st.reach (Code.rowAt c g.point g.act) m.store [] = .ok store events ctl →
      ctl.receivesValue env m g.origin = true ∧
      (∀ ms cells next, ctl = .overlap ms cells next →
        lastBind n.trace (.binding a name) =
          lastBind (m.afterRow st.id store events).trace (.binding a name)) ∧
      ∀ ts b, RowEvent.refBind (.binding a name) ts b ∉ events) :
    lastBind n.trace (.binding a name) = lastBind m.trace (.binding a name) := by
  obtain ⟨live, ⟨x, look, active⟩, room⟩ := stepStrand_next_shape step
  obtain rfl := Option.some.inj (found.symm.trans look)
  rw [stepStrand_row live found active room due runs] at step
  unfold rowStep at step
  have hr : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
  rw [hr] at step
  cases stack : st.frames with
  | nil => simp [stack] at step
  | cons g rest =>
    cases res : execRow st.reach (Code.rowAt c g.point g.act) m.store [] with
    | stuck why => simp [stack, res] at step
    | ok store events ctl =>
      simp only [stack, res] at step
      obtain ⟨received, launch, absent⟩ := row g rest stack store events ctl res
      have same (w : WindowStamp) :
          (({ m with store } : Machine P).emit st.id (w.kinds events)).noteClaims (RowEvent.accesses events) =
            m.afterStampedRow st.id store events w :=
        (Machine.afterStampedRow_eq m st.id store events w).symm
      have count (w : WindowStamp) :
          ((({ m with store } : Machine P).emit st.id (w.kinds events)).noteClaims
            (RowEvent.accesses events)).counts = m.counts := by
        rw [same]
        exact funext (Machine.afterStampedRow_counts _ _ _ _ _)
      have old (w : WindowStamp) : FrameStep.Allocated
          ((({ m with store } : Machine P).emit st.id (w.kinds events)).noteClaims (RowEvent.accesses events)) a :=
        ⟨by rw [count]; exact allocated.1, fun o i pre => by rw [count]; exact allocated.2 o i pre⟩
      have values (w : WindowStamp) : ctl.receivesValue env
          ((({ m with store } : Machine P).emit st.id (w.kinds events)).noteClaims (RowEvent.accesses events))
          g.origin = true := by
        cases ctl
        case input => simpa only [Control.receivesValue, count] using received
        case host fn args waits dest writes next =>
          cases waits
          · simpa only [Control.receivesValue, count] using received
          · exact rfl
        case create kind walk value dest next => cases kind <;> exact received
        all_goals exact rfl
      have still (w : WindowStamp) :
          lastBind ((({ m with store } : Machine P).emit st.id (w.kinds events)).noteClaims
            (RowEvent.accesses events)).trace (.binding a name) = lastBind m.trace (.binding a name) := by
        rw [PlaceFrame.trace_note]
        rw [Machine.emit, ite_eq_left (show ({ m with store } : Machine P).record = true from record)]
        show lastBind (appendEvents m.trace st.id (m.originOf st.id) (w.kinds events)) (.binding a name) = _
        refine last_absent fun ts b mem => ?_
        rcases List.mem_append.mp mem with row | window
        · obtain ⟨e, listed, eq⟩ := List.mem_map.mp row
          cases e with
          | access => cases eq
          | refBind => cases eq; exact absent ts b listed
        · obtain ⟨_, _, eq⟩ := List.mem_map.mp window
          cases eq
      have plain : lastBind (m.afterRow st.id store events).trace (.binding a name) =
          lastBind m.trace (.binding a name) := by
        rw [RowKept.trace_after _ record]
        exact RowEdits.last_unbound fun ⟨ts, b, mem⟩ => absent ts b mem
      exact (allocated_control (f := g) (name := name) (old _) (values _) step
        fun ms cells next eq => (launch ms cells next eq).trans (plain.trans (still _).symm)).trans (still _)

/-- A last binding after a step of a strand is the one before it, or comes from
the row the step runs: the trace after the row has it, or the row's control passes
it to the activation it begins. A row begins an atomic statement only on objects
with a record. -/
theorem step_binds (reach : R.ReachedWith K m) (step : stepStrand R.code R.env m s = .next n e) {r : Root}
    {i : Nat} {ts : List Place} {b : RefSupport} (last : lastBind n.trace r = some (i, ts, b)) :
    lastBind m.trace r = some (i, ts, b) ∨ ∃ st f u es ctl, R.Running m s st f ∧
      R.result m st f = .ok u es ctl ∧ (∀ o hd p, ctl = .atomicBegin o hd p → ∀ i ∈ hd.held o, m.obj? i ≠ none) ∧
      (lastBind (m.afterRow s u es).trace r = some (i, ts, b) ∨
        ∃ args, Begins ctl args ∧ ∃ z ∈ args, z.2.targets = some ts ∧ z.2.support = b) := by
  obtain ⟨hend, ⟨st, hs, hc⟩, hex⟩ := stepStrand_next_shape step
  obtain rfl : st.id = s := by
    simpa using List.find?_some (show m.strands.find? (·.id == s) = some st from hs)
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have shape := (reached_strands reach.1 reach.2.2.1).2.2 st mem
  cases hp : st.pending with
  | cons p ps =>
    rw [stepStrand_pending hend hs hc hex hp] at step
    exact .inl ((pending_silent step r).symm.trans last)
  | nil =>
    rcases shape.mode with mode | ⟨g, rest, ids, next, hfr, mode, _⟩ |
        ⟨g, rest, o, hd, seen, next, hfr, mode, _, _⟩ | ⟨g, rest, k', dest, writes, produced, hfr, mode⟩
    · rw [stepStrand_row hend hs hc hex hp mode] at step
      unfold rowStep at step
      have hr : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
      rw [hr] at step
      cases hfr : st.frames with
      | nil => simp [hfr] at step
      | cons f callers =>
        cases res : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] with
        | stuck why => simp [hfr, res] at step
        | ok store es ctl =>
          have run : R.Running m st.id st f :=
            ⟨⟨reach.2.2.1, reach.2.2.1.busy_row res, reach.2.2.1.calm hex⟩, hend, hs, hp, mode, callers, hfr⟩
          simp only [hfr, res] at step
          replace step := reach.plain run hfr step
          have admitted := admitted_control reach.1 run res
          have vals := HostCalls.supplied_counts (m' := m.afterRow st.id store es)
            (funext (Machine.afterRow_counts _ _ _ _)) (HostCalls.supplied_at reach.1 run hc res)
          refine .inr ⟨st, f, store, es, ctl, run, res, fun o hd p eq i held => ?_, ?_⟩
          · rw [eq] at step
            exact StackOrder.noted_recorded (StackOrder.begun_recorded step held)
          · rcases control_records (m := m.afterRow st.id store es) admitted vals step
              with silent | ⟨_, args, passes, _, _, _, records⟩
            · exact .inl ((silent r).symm.trans last)
            · refine (records r i ts b last).imp id fun passed => ⟨args, ?_, passed⟩
              rcases passes with ⟨e, d, p, eq, _⟩ | ⟨e, d, p, w, eq, _⟩ | ⟨e, rel, eq, _⟩
              · exact .inl ⟨e, d, p, eq⟩
              · exact .inr (.inl ⟨e, d, p, w, eq⟩)
              · exact .inr (.inr ⟨e, rel, eq⟩)
    · exact .inl ((join_silent hend hs hc hex hp mode (StackOrder.result_plain reach) step r).symm.trans last)
    · exact .inl ((atomic_silent hend hs hc hex hp mode step r).symm.trans last)
    · obtain ⟨vals, given⟩ := HostCalls.supplied_waiting reach.1 reach.2.2.1 mem mode
      exact .inl ((resume_silent hend hs hc hex hp mode vals given step r).symm.trans last)

/-- Nor does any other step change a last binding. -/
theorem other_binds (reach : R.ReachedWith K m) {src : StepSource} (step : stepAt R.code R.env m src = some n)
    (other : ∀ id, src ≠ .strand id) : Silent m.trace n.trace := by
  cases src with
  | host sid =>
    exact production_silent step fun x k d w n hx mode =>
      (HostCalls.supplied_waiting reach.1 reach.2.2.1 (List.mem_of_find?_eq_some hx) mode).1
  | terminate =>
    obtain ⟨_, _, _, _, _, _, _, trace⟩ := stepAt_terminate step
    rw [trace reach.2.2.1.inv.record]
    exact fun r => last_push ..
  | strand id => exact (other id rfl).elim

/-- A step records bindings only of an activation it begins, which are those
of the arguments its row passes, or of one a frame runs. -/
theorem step_records (reach : R.ReachedWith K m) (step : stepStrand R.code R.env m s = .next n e) (a : ActId) :
    Quiet a m.trace n.trace ∨
      (a ∈ n.store.acts ∧ ∃ st f u es ctl args, R.Running m s st f ∧
        R.result m st f = .ok u es ctl ∧ PassesTo m.counts f.origin ctl a args ∧
        (Unrecorded m.trace a → Passed n.trace a args)) ∨
      ∃ st f u es ctl, R.Running m s st f ∧ R.result m st f = .ok u es ctl ∧
        a = f.act ∧ Quiet a (m.afterRow st.id u es).trace n.trace := by
  obtain ⟨hend, ⟨st, hs, hc⟩, hex⟩ := stepStrand_next_shape step
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have shape := (reached_strands reach.1 reach.2.2.1).2.2 st mem
  cases hp : st.pending with
  | cons p ps =>
    rw [stepStrand_pending hend hs hc hex hp] at step
    exact .inl ((pending_silent step).quiet a)
  | nil =>
    rcases shape.mode with mode | ⟨g, rest, ids, next, hfr, mode, _⟩ |
        ⟨g, rest, o, hd, seen, next, hfr, mode, _, _⟩ | ⟨g, rest, k', dest, writes, produced, hfr, mode⟩
    · rw [stepStrand_row hend hs hc hex hp mode] at step
      unfold rowStep at step
      have hr : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
      rw [hr] at step
      cases hfr : st.frames with
      | nil => simp [hfr] at step
      | cons f callers =>
        cases res : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] with
        | stuck why => simp [hfr, res] at step
        | ok store es ctl =>
          have run : R.Running m s st f :=
            ⟨⟨reach.2.2.1, reach.2.2.1.busy_row res, reach.2.2.1.calm hex⟩, hend, hs, hp, mode, callers, hfr⟩
          simp only [hfr, res] at step
          replace step := reach.plain run hfr step
          have admitted := admitted_control reach.1 run res
          have vals := HostCalls.supplied_counts (m' := m.afterRow st.id store es)
            (funext (Machine.afterRow_counts _ _ _ _)) (HostCalls.supplied_at reach.1 run hc res)
          rcases control_quiet (m := m.afterRow st.id store es) admitted vals step a
            with quiet | ⟨begun, args, begins, passed⟩
          · by_cases same : a = f.act
            · exact .inr (.inr ⟨st, f, store, es, ctl, run, res, same, quiet⟩)
            · exact .inl ((row_quiet reach run res st.id same).trans quiet)
          · have count : (m.afterRow st.id store es).counts = m.counts := funext (Machine.afterRow_counts _ _ _ _)
            rw [count] at begins
            have same : a ≠ f.act := by
              intro equal
              have frame : f ∈ st.frames := by rw [hfr]; exact List.mem_cons_self
              exact begins.fresh (equal.symm ▸ reach.2.2.1.allocated mem frame)
            exact .inr (.inl ⟨begun, st, f, store, es, ctl, args, run, res, begins, fun new =>
              passed fun name => (row_quiet reach run res st.id same name).trans (new name)⟩)
    · exact .inl ((join_silent hend hs hc hex hp mode (StackOrder.result_plain reach) step).quiet a)
    · exact .inl ((atomic_silent hend hs hc hex hp mode step).quiet a)
    · obtain ⟨vals, given⟩ := HostCalls.supplied_waiting reach.1 reach.2.2.1 mem mode
      exact .inl ((resume_silent hend hs hc hex hp mode vals given step).quiet a)

/-- The same, naming of the activation whose row runs only that it is numbered. -/
theorem step_quiet_running (reach : R.ReachedWith K m) (step : stepStrand R.code R.env m s = .next n e) (a : ActId) :
    Quiet a m.trace n.trace ∨
      (a ∈ n.store.acts ∧ ∃ st f u es ctl args, R.Running m s st f ∧
        R.result m st f = .ok u es ctl ∧ PassesTo m.counts f.origin ctl a args ∧
        (Unrecorded m.trace a → Passed n.trace a args)) ∨
      (FrameStep.Allocated m a ∧ ∃ st f, R.Running m s st f ∧ st.completed = false ∧ f.act = a) := by
  rcases step_records reach step a with quiet | begun | ⟨st, f, _, _, _, run, _, same, _⟩
  · exact .inl quiet
  · exact .inr (.inl begun)
  · obtain ⟨_, _, found, _, _, _, stack⟩ := id run
    obtain ⟨_, ⟨st', found', hc⟩, _⟩ := stepStrand_next_shape step
    obtain rfl := Option.some.inj (found.symm.trans found')
    have mem : st ∈ m.strands := List.mem_of_find?_eq_some found
    have hf : f ∈ st.frames := by rw [stack]; exact List.mem_cons_self
    rw [same]
    exact .inr (.inr ⟨reach.2.2.1.allocated mem hf, st, f, run, hc, rfl⟩)

/-- An activation with a new record is begun by the step or already has a frame. -/
theorem step_quiet (reach : R.ReachedWith K m) (step : stepStrand R.code R.env m s = .next n e) (a : ActId) :
    Quiet a m.trace n.trace ∨
      (a ∈ n.store.acts ∧ ∃ st f u es ctl args, R.Running m s st f ∧
        R.result m st f = .ok u es ctl ∧ PassesTo m.counts f.origin ctl a args ∧
        (Unrecorded m.trace a → Passed n.trace a args)) ∨
      ∃ y ∈ m.strands, ∃ g ∈ y.frames, a = g.act := by
  rcases step_records reach step a with quiet | begun | ⟨st, f, _, _, _, run, _, same, _⟩
  · exact .inl quiet
  · exact .inr (.inl begun)
  · obtain ⟨_, _, found, _, _, _, stack⟩ := run
    exact .inr (.inr ⟨st, List.mem_of_find?_eq_some found, f, by rw [stack]; exact List.mem_cons_self, same⟩)

/-- An activation the counts have not numbered has no record. -/
theorem unrecorded {now : Prop} (reach : R.ReachedOver now K m) : ∀ a, ¬ FrameStep.Allocated m a → Unrecorded m.trace a := by
  refine reach.invariant (fun x => ∀ a, ¬ FrameStep.Allocated x a → Unrecorded x.trace a) ?_ ?_
  · refine fun a no name => StartState.unrecorded (fun eq => no ?_) name
    rw [eq]
    exact (FrameStep.inv_start R.code).acts _ (EntryStart.act_mem _)
  intro x y src hr _ k step a no name
  have path := hr.2.2.1
  have inv := path.inv
  have rel := (path.steps step).rel inv
  have older : ¬ FrameStep.Allocated x a := fun h =>
    no ⟨Nat.lt_of_lt_of_le h.1 (rel.grow a.1).1, FrameStep.reservedGrow h.2 fun z => (rel.grow z).2⟩
  have before := k a older name
  have absent : a ∉ y.store.acts := fun h => no (rel.now.acts a h)
  cases path.steps step with
  | @shift sid _ sh =>
    rcases sh.begun with ⟨_, trace⟩ | ⟨args, _, _, _, _, _, store, trace⟩ | ⟨_, _, _, _, trace⟩
    · rw [trace]
      exact before
    · rw [trace]
      refine (bind_quiet (by rfl) sid sh.next args [] (by simp) (fun eq => absent ?_) name).trans before
      rw [store, PlaceFrame.bind_acts, eq]
      exact List.mem_cons_self
    · rw [trace]
      exact ((drop_silent x sid sh.last).quiet a name).trans before
  | honest step => ?_
  cases src with
  | host sid =>
    exact (production_silent step (fun x k d w n hx mode =>
      (HostCalls.supplied_waiting hr.1 path (List.mem_of_find?_eq_some hx) mode).1) _).trans before
  | terminate =>
    obtain ⟨_, _, _, _, _, _, _, trace⟩ := stepAt_terminate step
    rw [trace inv.record, last_push]
    exact before
  | strand id =>
    change stepBy R.code R.env x id = some y at step
    obtain ⟨z, eff, hs⟩ := stepBy_next step
    unfold stepBy at step
    simp only [hs] at step
    split at step
    · obtain rfl := Option.some.inj step
      rcases step_quiet_running (n := z) hr hs a with quiet | ⟨begun, _⟩ | ⟨numbered, _⟩
      · exact (quiet name).trans before
      · exact (absent begun).elim
      · exact (older numbered).elim
    · cases step

/-- No binding of the entry's caller is recorded: no frame runs its
activation, and no step begins it again. -/
theorem caller_unrecorded {now : Prop} (reach : R.ReachedOver now K m) {a : ActId} (caller : CallerAct R a) : Unrecorded m.trace a := by
  refine (reach.invariant (fun x => FrameStep.Allocated x a ∧ Unrecorded x.trace a) ?_ ?_).2
  · obtain ⟨eq, lent⟩ := caller
    have mem : a ∈ (Code.entryStart (P := P) R.code).acts := by
      rw [eq]
      unfold EntryStart.acts
      cases (Code.entryStart (P := P) R.code).caller.isEmpty <;> simp
    refine ⟨(FrameStep.inv_start R.code).acts _ mem, fun name => StartState.unrecorded (fun same => ?_) name⟩
    rw [eq] at same
    unfold EntryStart.act at same
    cases some_ : (Code.entryStart (P := P) R.code).caller with
    | nil => exact lent some_
    | cons _ _ => simp [some_] at same
  intro x y src hr _ k step
  obtain ⟨old, k⟩ := k
  have path := hr.2.2.1
  have inv := path.inv
  have rel := (path.steps step).rel inv
  refine ⟨⟨Nat.lt_of_lt_of_le old.1 (rel.grow a.1).1, FrameStep.reservedGrow old.2 fun z => (rel.grow z).2⟩,
    fun name => ?_⟩
  have before := k name
  cases path.steps step with
  | @shift sid _ sh =>
    rcases sh.begun with ⟨_, trace⟩ | ⟨args, _, _, _, _, _, _, trace⟩ | ⟨_, _, _, _, trace⟩
    · rw [trace]
      exact before
    · rw [trace]
      exact (bind_quiet (by rfl) sid sh.next args [] (by simp) (fun eq =>
        List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _) (congrArg Prod.fst (eq.symm.trans caller.1)))
        name).trans before
    · rw [trace]
      exact ((drop_silent x sid sh.last).quiet a name).trans before
  | honest step => ?_
  cases src with
  | host sid =>
    exact (production_silent step (fun x k d w n hx mode =>
      (HostCalls.supplied_waiting hr.1 path (List.mem_of_find?_eq_some hx) mode).1) _).trans before
  | terminate =>
    obtain ⟨_, _, _, _, _, _, _, trace⟩ := stepAt_terminate step
    rw [trace inv.record, last_push]
    exact before
  | strand id =>
    change stepBy R.code R.env x id = some y at step
    obtain ⟨z, eff, hs⟩ := stepBy_next step
    unfold stepBy at step
    simp only [hs] at step
    split at step
    · obtain rfl := Option.some.inj step
      rcases step_quiet_running (n := z) hr hs a with
        quiet | ⟨_, _, _, _, _, _, _, _, _, begins, _⟩ | ⟨_, w, g, run, _, eq⟩
      · exact (quiet name).trans before
      · exact (begins.fresh old).elim
      · obtain ⟨_, _, found, _, _, callers, frames⟩ := run
        have mem : g ∈ w.frames := by rw [frames]; exact List.mem_cons_self
        exact (StackOrder.callerAct_apart hr (List.mem_of_find?_eq_some found) mem (eq ▸ caller)).elim
    · cases step

/-- A binding of the entry's caller holds no reference. -/
theorem caller_owned {now : Prop} (reach : R.ReachedOver now K m) {a : ActId} (caller : CallerAct R a) {name : String} {v : Held}
    (root : m.store.root? (.binding a name) = some v) : v.targets = none := by
  cases targets : v.targets with
  | none => rfl
  | some ts =>
    obtain ⟨_, _, last, _⟩ := recordedAt reach _ v ts root targets
    rw [caller_unrecorded reach caller name] at last
    cases last

/-- A step records no binding of an activation the counts have numbered, but
where the activation's own row is executed. -/
theorem source_quiet (reach : R.ReachedWith K m) {src : StepSource} {m' : Machine P}
    (step : stepAt R.code R.env m src = some m') {a : ActId} (old : FrameStep.Allocated m a)
    (away : ∀ t st f, src = .strand t → R.Running m t st f → st.completed = false → f.act ≠ a) :
    Quiet a m.trace m'.trace := by
  have path := reach.2.2.1
  cases src with
  | host sid =>
    exact fun name => production_silent step (fun x k d w n hx mode =>
      (HostCalls.supplied_waiting reach.1 path (List.mem_of_find?_eq_some hx) mode).1) _
  | terminate =>
    obtain ⟨_, _, _, _, _, _, _, trace⟩ := stepAt_terminate step
    intro name
    rw [trace path.inv.record, last_push]
  | strand id =>
    change stepBy R.code R.env m id = some m' at step
    obtain ⟨z, eff, hs⟩ := stepBy_next step
    unfold stepBy at step
    simp only [hs] at step
    split at step
    · obtain rfl := Option.some.inj step
      rcases step_quiet_running (n := z) reach hs a with
        quiet | ⟨_, _, _, _, _, _, _, _, _, begins, _⟩ | ⟨_, st, f, run, done, own⟩
      · exact quiet
      · exact (begins.fresh old).elim
      · exact (away id st f rfl run done own).elim
    · cases step

/-- What a step does after its row's events records no binding of an activation
the counts have numbered. -/
theorem control_after {es : List RowEvent} {ctl : Control P} {m' : Machine P} (reach : R.ReachedWith K m)
    (run : R.Running m s st f) (res : R.result m st f = .ok u es ctl)
    (step : stepBy R.code R.env m s = some m') {a : ActId} (old : FrameStep.Allocated m a) :
    Quiet a (m.afterRow s u es).trace m'.trace := by
  obtain ⟨z, eff, hs⟩ := stepBy_next step
  unfold stepBy at step
  simp only [hs] at step
  split at step
  · obtain rfl := Option.some.inj step
    obtain ⟨_, hend, found, pending, mode, callers, frames⟩ := id run
    obtain ⟨_, ⟨st', found', hc⟩, hex⟩ := stepStrand_next_shape hs
    obtain rfl := Option.some.inj (found.symm.trans found')
    have sid : st.id = s := by
      have h := List.find?_some (show m.strands.find? (·.id == s) = some st from found)
      simpa using h
    rw [stepStrand_row hend found hc hex pending mode] at hs
    unfold rowStep at hs
    rw [show ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach from rfl] at hs
    have ran : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] = .ok u es ctl := res
    simp only [frames, ran] at hs
    replace hs := reach.plain run frames hs
    have admitted := admitted_control reach.1 run ran
    have vals := HostCalls.supplied_counts (m' := m.afterRow st.id u es)
      (funext (Machine.afterRow_counts _ _ _ _)) (HostCalls.supplied_at reach.1 run hc ran)
    rw [← sid]
    rcases control_quiet (m := m.afterRow st.id u es) admitted vals hs a with
      quiet | ⟨_, _, begins, _⟩
    · exact quiet
    · exact (begins.fresh ⟨by rw [Machine.afterRow_counts]; exact old.1, FrameStep.reservedGrow old.2 fun z =>
        Nat.le_of_eq (by rw [Machine.afterRow_counts])⟩).elim
  · cases step

/-- A row that puts no reference into a whole root records no binding. -/
theorem row_unbound {es : List RowEvent} (reach : R.ReachedWith K m) (id : StrandId)
    (none_ : ∀ r ts b, RowEvent.refBind r ts b ∉ es) (a : ActId) : Quiet a m.trace (m.afterRow id u es).trace := by
  rw [RowKept.trace_after _ (recording reach)]
  apply quiet_append
  intro k hk r ts b eq
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
  cases x with
  | access => cases eq
  | refBind r' ts' b' => exact (none_ _ _ _ hx).elim

private theorem row {es : List RowEvent} {ctl : Control P} {accs : List Access} {eff : List Effect}
    (k : All T m.store m.trace m.strands) (reach : R.ReachedWith K m) (run : R.Running m s st f)
    (stack : st.frames = f :: fs) (done : st.completed = false) (res : R.result m st f = .ok u es ctl)
    (hc : applyControl R.env (m.afterRow st.id u es) { st with steps := st.steps + 1, frames := f :: fs }
      f fs ctl accs eff = .next n e)
    (after : R.ReachedOver False K (commit n e)) (live : n.ended = none) : All T n.store n.trace n.strands := by
  have found := run.2.2.1
  have empty := run.2.2.2.1
  have mode := run.2.2.2.2.1
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some found
  have hid : st.id = s := by
    have h₂ := List.find?_some (show m.strands.find? (·.id == s) = some st from found)
    simpa using h₂
  subst hid
  have all := (k st mem).1.running mode
  have order := StackOrder.activationOrder reach mem
  rw [stack] at all order
  simp only [Stack] at all
  obtain ⟨⟨id, origin, input⟩, tail⟩ := all
  have below : Stack T u (m.afterRow st.id u es).trace st.holding st.id fs := by
    apply tail.keep
    intro g hg _
    have lt := ((List.pairwise_cons.mp order).1 g hg).2
    exact row_holds reach run res st.id (fun eq => Nat.ne_of_lt lt (congrArg R.order.rank eq))
  have old : Others T u (m.afterRow st.id u es).trace m.strands st.id := by
    intro y hy ne
    refine (k.others st.id y hy ne).keep fun a ha _ => ?_
    exact row_holds reach run res st.id (fun eq => ne (ha.symm.trans ((congrArg (R.order.home ·.1) eq).trans id)))
  have idle : ∀ o hd p, ctl = .atomicBegin o hd p → st.holding = [] := by
    intro o hd p eq
    rw [eq] at hc
    exact (ctlAtomicBegin_strands hc).1
  have land := T.landing reach run stack res idle input
  have count : (m.afterRow st.id u es).counts = m.counts := funext (Machine.afterRow_counts _ _ _ _)
  have hstore : (m.afterRow st.id u es).store = u := Machine.afterRow_store _ _ _ _
  refine control (st := { st with steps := st.steps + 1, frames := f :: fs }) (y := st)
    ?_ mode empty rfl id origin ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl
    (HostCalls.supplied_counts count (HostCalls.supplied_at reach.1 run done res)) hc after live
  · rw [hstore, Machine.afterRow_strands]
    exact old
  · rw [hstore]
    exact below
  · rw [hstore]
    exact land
  · rw [count]
    intro g hg eq
    have lt := StackOrder.counted reach mem (show g ∈ st.frames by rw [stack]; exact hg)
    rw [eq] at lt
    exact absurd lt (Nat.lt_irrefl _)
  · intro z hz eq
    rw [Machine.afterRow_strands] at hz
    rw [count] at eq
    have inv := reach.2.2.1.inv
    have reserved := inv.ids z hz
    rw [eq] at reserved
    exact Nat.lt_irrefl _ (reserved f.origin (m.counts f.origin).started (List.prefix_refl _))
  · rw [count]
    have old := unrecorded reach (f.origin, (m.counts f.origin).acts) fun h => Nat.lt_irrefl _ h.1
    refine fun name => (row_quiet reach run res st.id ?_ name).trans (old name)
    intro eq
    have lt := StackOrder.counted reach mem (show f ∈ st.frames by rw [stack]; exact List.mem_cons_self)
    rw [← eq] at lt
    exact Nat.lt_irrefl _ lt
  · rw [count]
    have old := unrecorded reach (f.origin ++ [(m.counts f.origin).started], 0) fun h =>
      Nat.lt_irrefl _ (h.2 f.origin _ (List.prefix_refl _))
    refine fun name => (row_quiet reach run res st.id ?_ name).trans (old name)
    intro eq
    have reserved := (reach.2.2.1.allocated mem (show f ∈ st.frames by rw [stack]; exact List.mem_cons_self)).2
    rw [← eq] at reserved
    exact Nat.lt_irrefl _ (reserved f.origin (m.counts f.origin).started (List.prefix_refl _))
  · intro entry args dests p N eq reachN hN passed quiet
    subst eq
    rw [count]
    rw [hstore, count] at hN
    rw [count] at passed
    exact T.call (st := st) reach run stack res input reachN hN passed quiet
  · intro entry args rel eq
    subst eq
    rw [count, hstore]
    refine ⟨T.replaced (st := st) reach run stack res input, fun N reachN hN passed kept =>
      T.tail (st := st) reach run stack res input reachN hN passed fun g hg => ?_⟩
    have lt := ((List.pairwise_cons.mp order).1 g hg).2
    have first := row_holds reach run res st.id (fun eq => Nat.ne_of_lt lt (congrArg R.order.rank eq))
    exact ⟨fun name r p => first.1 name r ((kept g hg).1 name r p), first.2.trans (kept g hg).2⟩
  · intro entry args dest p walk N eq reachN hN passed
    subst eq
    rw [count]
    rw [hstore, count] at hN
    rw [count] at passed
    exact T.start (st := st) reach run stack res input reachN hN passed
  · rw [Machine.afterRow_strands]
    exact found

private theorem strand (k : All T m.store m.trace m.strands) (reach : R.ReachedWith K m)
    (step : stepStrand R.code R.env m s = .next n e) (after : R.ReachedOver False K (commit n e))
    (live : n.ended = none) : All T n.store n.trace n.strands := by
  obtain ⟨hend, ⟨st, hs, hc⟩, hex⟩ := stepStrand_next_shape step
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have shape := (reached_strands reach.1 reach.2.2.1).2.2 st mem
  obtain ⟨ready, owing⟩ := k st mem
  have old := k.others st.id
  cases hp : st.pending with
  | cons p ps =>
    have due := due_at reach hs
    rw [hp] at due
    have mode := ready.pending (by rw [hp]; simp)
    rw [stepStrand_pending hend hs hc hex hp] at step
    exact pending (st := { st with steps := st.steps + 1, pending := ps })
      (fun _ _ _ _ he => StackOrder.life_plain reach he) old mode (ready.running mode) (fun a g rest mem => owing a g rest (by rw [hp]; exact mem)) due step
  | nil =>
    rcases shape.mode with mode | ⟨g, rest, ids, next, hfr, mode, _⟩ |
        ⟨g, rest, o, hd, seen, next, hfr, mode, _, _⟩ | ⟨g, rest, k', dest, writes, produced, hfr, mode⟩
    · rw [stepStrand_row hend hs hc hex hp mode] at step
      unfold rowStep at step
      have hr : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
      rw [hr] at step
      cases hfr : st.frames with
      | nil => simp [hfr] at step
      | cons f callers =>
        cases res : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] with
        | stuck why => simp [hfr, res] at step
        | ok store es ctl =>
          have run : R.Running m s st f :=
            ⟨⟨reach.2.2.1, reach.2.2.1.busy_row res, reach.2.2.1.calm hex⟩, hend, hs, hp, mode, callers, hfr⟩
          simp only [hfr, res] at step
          replace step := reach.plain run hfr step
          exact row k reach run hfr hc res step after live
    · have steps := StackOrder.joining_filled hend hs hc hex hp mode
        (StackOrder.result_plain reach) step
      have q := join_silent hend hs hc hex hp mode (StackOrder.result_plain reach) step
      have hk := fun a => kept_of steps q a
      simp only [Ready, mode, hfr, resume] at ready
      rw [ReplaySteps.joining_strands hend hs hc hex hp mode step]
      simp only [Strand.goto, hfr]
      exact (old.keep fun _ _ _ a _ _ => hk a).set rfl
        ⟨Ready.run rfl (ready.2.1.keep fun x _ _ => hk x.act), .empty hp⟩
    · have q := atomic_silent hend hs hc hex hp mode step
      have hk := kept_same (StackOrder.atomic_store hend hs hc hex hp mode step) q
      suffices All T m.store m.trace n.strands from this.keep hk
      simp only [Ready, mode, hfr, resume] at ready
      simp only [stepStrand, hend, hs, hc, hex, hp, mode, Bool.false_eq_true, ↓reduceIte,
        atomicStep] at step
      repeat' split at step
      all_goals first
        | (cases step; done)
        | (cases step
           simp only [setStrand_strands, Machine.emit_strands, Strand.goto, hfr]
           refine old.set rfl ⟨?_, by first | exact .empty rfl | exact .empty hp⟩
           first | exact ready.2.1 | exact ⟨rfl, ready.2.1, ready.2.2⟩ | exact ready)
    · obtain ⟨vals, given⟩ := HostCalls.supplied_waiting reach.1 reach.2.2.1 mem mode
      have hk := fun a => kept_of (StackOrder.Filled.resume (over := []) .refl hend hs hc hex hp mode vals given step)
        (resume_silent hend hs hc hex hp mode vals given step) a
      simp only [Ready, mode] at ready
      rw [resumed_strands hend hs hc hex hp hfr mode step]
      exact (old.keep fun _ _ _ a _ _ => hk a).set rfl
        ⟨Ready.run rfl (ready.2.keep fun x _ _ => hk x.act), .empty hp⟩

private theorem reached {now : Prop} (reach : R.ReachedOver now K m) :
    m.ended = none → All T m.store m.trace m.strands := by
  refine reach.invariant (fun x => x.ended = none → All T x.store x.trace x.strands) ?_ ?_
  · intro _ x hx
    have own := reach.2.2.1.start.home hx
    simp only [Machine.start, Machine.startAt, List.mem_singleton] at hx
    subst hx
    exact ⟨Ready.run rfl ⟨⟨own, own, T.initial (reach.earlier reach.2.2.1.start reach.2.2.1.2).landed⟩, trivial⟩, .empty rfl⟩
  intro x y src hr after k step live
  have path := hr.2.2.1
  cases path.steps step with
  | @shift sid _ sh =>
    have before := k sh.live
    have mem := List.mem_of_find?_eq_some sh.found
    have same : sh.st.id = sid := StepWalk.found_id sh.found
    have mine := (before sh.st mem).1.running sh.mode
    rw [sh.frames] at mine
    simp only [Stack] at mine
    obtain ⟨⟨id, origin, top⟩, below⟩ := mine
    obtain ⟨fn, j, _, at_, _⟩ := path.idles.node sh.f.point sh.waits
    have moved := T.move sh.pt sh.origin at_ (sh.node.trans at_) top
    have home := sh.home (origin.trans same)
    have stack : Stack T x.store x.trace sh.st.holding sh.st.id
        ({ sh.f with point := sh.pt, origin := sh.origin } :: sh.rest) := ⟨⟨id, home.trans same.symm, moved⟩, below⟩
    rw [sh.strands, setStrand_strands]
    rcases sh.begun with ⟨store, trace⟩ | ⟨args, _, _, own, above, _, store, trace⟩ | ⟨_, _, _, store, trace⟩
    · rw [store, trace]
      exact (before.others sh.st.id).set rfl ⟨Ready.run sh.mode stack, .empty rfl⟩
    · have hk : ∀ a, a ≠ sh.next → Holds x.store x.trace y.store y.trace a := by
        intro a ne
        rw [store, trace]
        exact ⟨Keeps.bind a ne, bind_quiet (by rfl) sid sh.next args [] (by simp) ne⟩
      refine ((before.others sh.st.id).keep fun z _ ne a ha _ => hk a fun eq =>
        ne (ha.symm.trans ((congrArg (R.order.home ·.1) eq).trans (own.trans same.symm)))).set rfl
          ⟨Ready.run sh.mode (stack.keep fun z hz _ => hk z.act fun eq => ?_), .empty rfl⟩
      have lt : R.order.rank z.act < R.order.rank sh.next := by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact above sh.f List.mem_cons_self
        · exact above z (List.mem_cons_of_mem _ hz)
      exact Nat.ne_of_lt lt (congrArg R.order.rank eq)
    · rw [store, trace]
      have hk := kept_of (u := x.store) (over := [sh.last]) (.drop .refl List.mem_cons_self) (drop_silent x sid sh.last)
      exact ((before.others sh.st.id).keep fun _ _ _ a _ _ => hk a).set rfl
        ⟨Ready.run sh.mode (stack.keep fun z _ _ => hk z.act), .empty rfl⟩
  | honest step => ?_
  cases src with
  | host sid =>
    have vals := fun z k d w n (hz : x.strand? sid = some z) mode =>
      (HostCalls.supplied_waiting hr.1 path (List.mem_of_find?_eq_some hz) (k := k) (dest := d)
        (writes := w) (next := n) (produced := none) mode).1
    have hk := fun a => kept_of (StackOrder.Filled.production (over := []) .refl step vals)
      (production_silent step vals) a
    obtain ⟨z, k', dest, writes, next, on, _, mem, _, _, mode, strands⟩ := HostCalls.produced_strands step
    have before := k on
    have waits := (before z mem).1
    simp only [Ready, mode] at waits
    rw [strands]
    refine ((before.others z.id).keep fun _ _ _ a _ _ => hk a).set rfl ?_
    exact ⟨⟨waits.1, waits.2.keep fun x _ _ => hk x.act⟩, .empty waits.1⟩
  | terminate =>
    obtain ⟨_, ended, _⟩ := stepAt_terminate step
    rw [ended] at live
    cases live
  | strand id =>
    change stepBy R.code R.env x id = some y at step
    obtain ⟨z, eff, hs⟩ := stepBy_next step
    unfold stepBy at step
    simp only [hs] at step
    split at step
    · obtain rfl := Option.some.inj step
      exact strand (n := z) (k (stepStrand_next_shape hs).1) hr hs after live
    · cases step

variable (T) in
/-- At every machine a realized run reaches, every strand that goes on has
the fact at the point where it goes on. -/
theorem ready {now : Prop} (reach : R.ReachedOver now K m) (live : m.ended = none) (mem : st ∈ m.strands) :
    Ready T m.store m.trace st :=
  (reached reach live st mem).1

variable (T) in
/-- And every activation it owes the end of, while it has a frame, is as the
self-tail transfer that replaced it left it. -/
theorem owing {now : Prop} (reach : R.ReachedOver now K m) (live : m.ended = none) (mem : st ∈ m.strands) :
    Owing T m.store m.trace st :=
  (reached reach live st mem).2

end Kernel.FrameSteps
