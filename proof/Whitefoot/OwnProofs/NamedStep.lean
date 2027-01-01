module

public import Whitefoot.OwnProofs.NamedContexts
public import Whitefoot.OwnProofs.MemberActions

/-!
# One step under other root names

A machine and its reading under other names (`Reading`) take the same step: the
inputs give the strand its turn in both or in neither, a debt is the same debt,
and a row and its control go on alike. `Onward` says what the frames after each
control must be, which depends on how the stack is read and so is the caller's.

The strand's own count of steps goes up by one in both. How the counts of the
two correspond is part of how a strand is read, so the reading after the step
has another such correspondence, which agrees with the old one on every other
strand (`tick`).
-/

@[expose] public section


namespace Kernel.NamedSteps

variable {P Q : Type} {g : Root → Root} {k : List (Frame P) → List (Frame Q)} {f f' : Strand P → Strand Q}
  {m m' : Machine P} {n : Machine Q}

/-! ## The turn -/

/-- The two executions order their effects alike. Exhaustion and what the host
gives are asked where they are used. -/
structure SameOrders (env env' : Env) : Prop where
  shared : env'.inputs.sharedOrder = env.inputs.sharedOrder
  host : env'.inputs.hostOrder = env.inputs.hostOrder
  handles : env'.inputs.handleEndOrder = env.inputs.handleEndOrder
  first : env'.inputs.firstEnd = env.inputs.firstEnd
  stop : env'.inputs.termination = env.inputs.termination

theorem SameOrders.refl (env : Env) : SameOrders env env := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem Reading.reread (h : Reading g f m n) (same : ∀ st ∈ m.strands, f st = f' st) : Reading g f' m n :=
  { h with strands := h.strands.trans (List.map_congr_left same) }

theorem Reading.strand (h : Reading g f m n) (ids : ∀ st, (f st).id = st.id) (s : StrandId) :
    n.strand? s = (m.strand? s).map f := by
  unfold Machine.strand?
  rw [h.strands, List.find?_map]
  have same : (fun x : Strand Q => x.id == s) ∘ f = fun x : Strand P => x.id == s :=
    funext fun x => congrArg (· == s) (ids x)
  rw [same]

theorem Reading.originOf (h : Reading g f m n) (ids : ∀ st, (f st).id = st.id)
    (origins : ∀ st, (f st).origin = st.origin) (s : StrandId) : n.originOf s = m.originOf s := by
  unfold Machine.originOf
  rw [h.strand ids]
  cases m.strand? s with
  | none => rfl
  | some st => exact origins st

theorem Reading.inTurn (h : Reading g f m n) (ids : ∀ st, (f st).id = st.id)
    (origins : ∀ st, (f st).origin = st.origin) {env env' : Env} (orders : SameOrders env env') (s : StrandId)
    (es : List Effect) : stepInTurn env' n s es = stepInTurn env m s es := by
  have one : ∀ (i : Nat) (e : Effect), Kernel.inTurn env' n s i e = Kernel.inTurn env m s i e := by
    intro i e
    cases e with
    | inner => rfl
    | shared => simp only [Kernel.inTurn, h.originOf ids origins, h.shared, orders.shared]
    | host => simp only [Kernel.inTurn, h.originOf ids origins, h.hostDone, orders.host, terminatesBy, orders.stop]
    | handleEnd o => simp only [Kernel.inTurn, h.originOf ids origins, h.obj, orders.handles]
    | ending => simp only [Kernel.inTurn, h.originOf ids origins, h.ends, orders.first]
  unfold stepInTurn
  refine congrArg (List.all (List.range es.length)) (funext fun i => ?_)
  cases es[i]? with
  | none => rfl
  | some e => exact one _ e

/-! ## The count of a strand's steps -/

/-- The correspondence of counts after one more step of strand `s`, which had
taken `i`. -/
def tick (steps : StrandId → Nat → Nat) (s : StrandId) (i : Nat) : StrandId → Nat → Nat :=
  fun t j => if t = s ∧ j = i + 1 then steps s i + 1 else steps t j

theorem tick_next (steps : StrandId → Nat → Nat) (s : StrandId) (i : Nat) :
    tick steps s i s (i + 1) = steps s i + 1 := by
  unfold tick
  exact ite_eq_left ⟨rfl, rfl⟩

theorem tick_other {steps : StrandId → Nat → Nat} {s t : StrandId} {i j : Nat} (other : ¬ (t = s ∧ j = i + 1)) :
    tick steps s i t j = steps t j := by
  unfold tick
  exact ite_eq_right other

variable {p : P → Q} {tests : StrandId → List Held → Test} {steps : StrandId → Nat → Nat} {st : Strand P}

/-- No strand of the machine is read otherwise once the count is ticked. -/
theorem Reading.ticked (h : Reading g (namedStrand g p tests k steps) m n) (once : (m.strands.map (·.id)).Nodup)
    {s : StrandId} (found : m.strand? s = some st) :
    Reading g (namedStrand g p tests k (tick steps s st.steps)) m n := by
  refine h.reread fun x mem => ?_
  have same : tick steps s st.steps x.id x.steps = steps x.id x.steps := by
    refine tick_other fun both => ?_
    have hit := OwnStep.find?_of_nodup once mem
    rw [both.1] at hit
    have eq : st = x := Option.some.inj (found.symm.trans hit)
    rw [eq] at both
    exact absurd both.2 (Nat.ne_of_lt (Nat.lt_succ_self x.steps))
  exact congrArg (fun c => ({ namedStrand g p tests k steps x with steps := c } : Strand Q)) same.symm

theorem namedStrand_tick (s : StrandId) (at_ : st.id = s) :
    namedStrand g p tests k (tick steps s st.steps) { st with steps := st.steps + 1 } =
      { namedStrand g p tests k steps st with steps := (namedStrand g p tests k steps st).steps + 1 } := by
  subst at_
  exact congrArg (fun c => ({ namedStrand g p tests k steps st with steps := c } : Strand Q))
    (tick_next steps st.id st.steps)

/-! ## The controls of a row -/

/-- What the control of the second row and the stack after it must be, for the
control of the first: the same statement, its places in the other names, and
frames that the reading `k` of the stack gives. -/
inductive Onward (g : Root → Root) (p : P → Q) (k : List (Frame P) → List (Frame Q)) (test : List Held → Test)
    (env env' : Env) (counts : StrandId → Counts) (a : Frame P) (as : List (Frame P)) (b : Frame Q)
    (bs : List (Frame Q)) :
    Control P → Control Q → Prop
  | goto {next : P} {next' : Q} (stack : k ({ a with point := next } :: as) = { b with point := next' } :: bs) :
      Onward g p k test env env' counts a as b bs (.goto next) (.goto next')
  | call {entry resume : P} {entry' resume' : Q} {args : List (String × Held)} {dests : List Place}
      (fix : Fixed g (a.origin, (counts a.origin).acts))
      (stack : k ({ point := entry, act := (a.origin, (counts a.origin).acts), dests, origin := a.origin } ::
          { a with point := resume } :: as) =
        { point := entry', act := (a.origin, (counts a.origin).acts), dests := dests.map (Place.renamed g),
          origin := a.origin } :: { b with point := resume' } :: bs) :
      Onward g p k test env env' counts a as b bs (.call entry args dests resume)
        (.call entry' (args.map fun x => (x.1, x.2.renamed g)) (dests.map (Place.renamed g)) resume')
  | ret {results : List Owned} {c : Frame P} {cs : List (Frame P)} {d : Frame Q} {ds : List (Frame Q)}
      (above : as = c :: cs) (above' : bs = d :: ds) (act : b.act = a.act) (fix : Fixed g a.act)
      (children : b.children.isEmpty = a.children.isEmpty) (dests : b.dests = a.dests.map (Place.renamed g))
      (stack : k (c :: cs) = d :: ds) :
      Onward g p k test env env' counts a as b bs (.ret results) (.ret results)
  | tail {entry : P} {entry' : Q} {args : List (String × Held)} {rel : List (Place × (Owned → List ObjId))}
      (act : b.act = a.act) (children : b.children.isEmpty = a.children.isEmpty)
      (fix : Fixed g (a.origin, (counts a.origin).acts))
      (stack : k (
          { point := entry, act := (a.origin, (counts a.origin).acts), dests := a.dests, origin := a.origin } ::
            as) =
        { point := entry', act := (a.origin, (counts a.origin).acts), dests := b.dests, origin := a.origin } ::
          bs) :
      Onward g p k test env env' counts a as b bs (.tail entry args rel)
        (.tail entry' (args.map fun x => (x.1, x.2.renamed g)) (rel.map fun x => (x.1.renamed g, x.2)))
  | scopeExit {ends : List String} {rel : List (Place × (Owned → List ObjId))} {next : P} {next' : Q}
      (stack : k ({ a with point := next } :: as) = { b with point := next' } :: bs) :
      Onward g p k test env env' counts a as b bs (.scopeExit ends rel next)
        (.scopeExit ends (rel.map fun x => (x.1.renamed g, x.2)) next')
  | create {kind : ObjKind} {walk : Owned → List ObjId} {v : Owned} {dest : Place} {next : P} {next' : Q}
      (stack : k ({ a with point := next } :: as) = { b with point := next' } :: bs) :
      Onward g p k test env env' counts a as b bs (.create kind walk v dest next)
        (.create kind walk v (dest.renamed g) next')
  | share {o : ObjId} {dest : Place} {next : P} {next' : Q}
      (stack : k ({ a with point := next } :: as) = { b with point := next' } :: bs) :
      Onward g p k test env env' counts a as b bs (.share o dest next) (.share o (dest.renamed g) next')
  | close {handle dest : Place} {next : P} {next' : Q}
      (stack : k ({ a with point := next } :: as) = { b with point := next' } :: bs) :
      Onward g p k test env env' counts a as b bs (.close handle dest next)
        (.close (handle.renamed g) (dest.renamed g) next')
  | atomicBegin {o : ObjId} {header : Atomic} {next : P} :
      Onward g p k test env env' counts a as b bs (.atomicBegin o header next)
        (.atomicBegin o (namedHeader g test header) (p next))
  | atomicEnd {next : P} {next' : Q}
      (stack : k ({ a with point := next } :: as) = { b with point := next' } :: bs) :
      Onward g p k test env env' counts a as b bs (.atomicEnd next) (.atomicEnd next')
  | host {fn : HostFn} {args : List Owned} {dest : Place} {writes : List Place} {next : P} {next' : Q}
      (produced : ∀ o c, env'.inputs.hostOutcome o c = (env.inputs.hostOutcome o c).renamed g)
      (written : ∀ o c, env'.inputs.hostWrites o c = (env.inputs.hostWrites o c).map (Held.renamed g))
      (stack : k ({ a with point := next } :: as) = { b with point := next' } :: bs) :
      Onward g p k test env env' counts a as b bs (.host fn args false dest writes next)
        (.host fn args false (dest.renamed g) (writes.map (Place.renamed g)) next')
  | input {dest : Place} {next : P} {next' : Q}
      (gives : ∀ o c, env'.inputs.inputValue o c = (env.inputs.inputValue o c).renamed g)
      (stack : k ({ a with point := next } :: as) = { b with point := next' } :: bs) :
      Onward g p k test env env' counts a as b bs (.input dest next) (.input (dest.renamed g) next')
  | start {entry next : P} {entry' next' : Q} {args : List (String × Held)} {dest : Option Place}
      {walk : Option (Owned → List ObjId)} (fix : Fixed g (a.origin ++ [(counts a.origin).started], 0))
      (first : k [{ point := entry, act := (a.origin ++ [(counts a.origin).started], 0),
          origin := a.origin ++ [(counts a.origin).started] }] =
        [{ point := entry', act := (a.origin ++ [(counts a.origin).started], 0),
          origin := a.origin ++ [(counts a.origin).started] }])
      (stack : k ({ a with
            point := next, children := a.children ++ [a.origin ++ [(counts a.origin).started]] } :: as) =
        { b with point := next', children := b.children ++ [a.origin ++ [(counts a.origin).started]] } :: bs) :
      Onward g p k test env env' counts a as b bs (.start entry args dest next walk)
        (.start entry' (args.map fun x => (x.1, x.2.renamed g)) (dest.map (Place.renamed g)) next' walk)
  | join {next : P} (children : b.children = a.children)
      (stack : k ({ a with children := [] } :: as) = { b with children := [] } :: bs) :
      Onward g p k test env env' counts a as b bs (.join next) (.join (p next))
  | joinOne {dest : Place} {next : P} (children : b.children = a.children)
      (stack : ∀ i, k ({ a with children := a.children.filter (· != i) } :: as) =
        { b with children := a.children.filter (· != i) } :: bs) :
      Onward g p k test env env' counts a as b bs (.joinOne dest next) (.joinOne (dest.renamed g) (p next))
  | lastRet {results : List Owned} (above : as = []) (above' : bs = []) (act : b.act = a.act) (fix : Fixed g a.act)
      (children : b.children.isEmpty = a.children.isEmpty) :
      Onward g p k test env env' counts a as b bs (.ret results) (.ret results)
  | hostWaits {fn : HostFn} {args : List Owned} {dest : Place} {writes : List Place} {next : P}
      (stack : k ({ a with point := next } :: as) = { b with point := p next } :: bs) :
      Onward g p k test env env' counts a as b bs (.host fn args true dest writes next)
        (.host fn args true (dest.renamed g) (writes.map (Place.renamed g)) (p next))
  | endExecution {fn : HostFn} {args : List Owned} {status : Held} {dest dest' : Option Place} :
      Onward g p k test env env' counts a as b bs (.endExecution fn args status dest)
        (.endExecution fn args status dest')

/-- The control and its counterpart lead to machines that read alike. -/
theorem Onward.takes {env env' : Env} {a : Frame P} {as : List (Frame P)} {b : Frame Q} {bs : List (Frame Q)}
    {ctl : Control P} {ctl' : Control Q} {xs xs' : List Access} {es es' : List Effect}
    (h : Reading g (namedStrand g p tests k steps) m n) (R : Names g) (empty : ∀ fs, (k fs).isEmpty = fs.isEmpty)
    (zero : ∀ s, steps s 0 = 0) (straight : st.redirect = []) (origin : b.origin = a.origin)
    (on : Onward g p k (tests st.id) env env' m.counts a as b bs ctl ctl')
    (ok : applyControl env m st a as ctl xs es = .next m' es') :
    ∃ n', applyControl env' n (namedStrand g p tests k steps st) b bs ctl' xs' es = .next n' es' ∧
      Reading g (namedStrand g p tests k steps) m' n' := by
  have F := namedStrand_map (g := g) p tests steps empty
  have M := namedStrand_modes (g := g) (k := k) p tests steps
  cases on with
  | goto stack => exact h.goto F stack ok
  | call fix stack => exact h.call R F origin fix stack ok
  | ret above above' act fix children dests stack =>
    subst above above'
    exact h.ret R F straight act fix children dests stack ok
  | tail act children fix stack => exact h.tail R F straight origin act children fix stack ok
  | scopeExit stack => exact h.scopeExit R F straight stack ok
  | create stack => exact h.creates R F straight origin stack ok
  | share stack => exact h.shares R F straight stack ok
  | close stack => exact h.closes R F straight stack ok
  | @atomicBegin o header next =>
    exact h.atomicBegin (header := header) (header' := namedHeader g (tests st.id) header) F M rfl rfl ok
  | atomicEnd stack => exact h.atomicEnd F M stack ok
  | host outcome written stack => exact h.hosts R F straight origin outcome written stack ok
  | input gives stack => exact h.inputs R F straight origin gives stack ok
  | start fix first stack => exact h.starts R empty origin zero fix first stack ok
  | join children stack => exact h.join empty children stack ok
  | joinOne children stack => exact h.joinOne R empty children stack ok
  | lastRet above above' act fix children =>
    subst above above'
    exact h.lastRet R empty straight act fix children ok
  | hostWaits stack => exact h.waits empty origin stack ok
  | endExecution => exact h.endsExecution rfl origin ok

/-! ## A step -/

section Steps

variable {C D : Type} [Code C P] [Code D Q] {c : C} {d : D} {env env' : Env} {s : StrandId}

/-- Two strand steps that read alike are the same step under the inputs. -/
theorem Reading.allowed (h : Reading g f m n) (ids : ∀ st, (f st).id = st.id)
    (origins : ∀ st, (f st).origin = st.origin) (orders : SameOrders env env')
    (taken : stepBy c env m s = some m') {m₁ : Machine P} {es : List Effect}
    (ran : stepStrand c env m s = .next m₁ es)
    (other : ∃ n₁, stepStrand d env' n s = .next n₁ es ∧ Reading g f' m₁ n₁) :
    ∃ n', stepBy d env' n s = some n' ∧ Reading g f' m' n' := by
  obtain ⟨n₁, ran', next⟩ := other
  unfold stepBy at taken ⊢
  rw [ran] at taken
  rw [ran']
  simp only at taken ⊢
  rw [h.inTurn ids origins orders]
  split at taken <;> try contradiction
  rename_i turn
  cases taken
  exact ⟨_, ite_eq_left turn, next.commits es⟩

/-- A step a strand owes is the same step under the other names. -/
theorem Reading.stepOwed (h : Reading g (namedStrand g p tests k steps) m n) (R : Names g)
    (empty : ∀ fs, (k fs).isEmpty = fs.isEmpty)
    (origins : ∀ st, (namedStrand g p tests k steps st).origin = st.origin) (orders : SameOrders env env')
    (once : (m.strands.map (·.id)).Nodup) (taken : stepBy c env m s = some m') (ready : n.exhausted env' = false)
    (found : m.strand? s = some st) {q : Pending} {rest : List Pending} (owed : st.pending = q :: rest)
    (fixed : ∀ act, q = .drop act → Fixed g act) :
    ∃ n', stepBy d env' n s = some n' ∧
      Reading g (namedStrand g p tests k (tick steps s st.steps)) m' n' := by
  have id_ : st.id = s := by simpa using List.find?_some found
  cases ran : stepStrand c env m s with
  | next m₁ es =>
    obtain ⟨live, ⟨st', hit, active⟩, going⟩ := stepStrand_next_shape ran
    obtain rfl : st = st' := Option.some.inj (found.symm.trans hit)
    refine h.allowed (fun _ => rfl) origins orders taken ran ?_
    rw [stepStrand_pending live found active going owed] at ran
    have found' := (h.strand (fun _ => rfl) s).trans (congrArg (Option.map (namedStrand g p tests k steps)) found)
    rw [stepStrand_pending (p := q.renamed g) (rest := rest.map (Pending.renamed g)) (h.ended.trans live) found'
      active ready (congrArg (List.map (Pending.renamed g)) owed)]
    obtain ⟨n₁, same, next⟩ := (h.ticked once found).owed R (namedStrand_map p tests (tick steps s st.steps) empty)
      fixed ran
    refine ⟨n₁, ?_, next⟩
    rw [← same]
    exact congrArg (fun y : Strand Q => pendingStep n { y with pending := rest.map (Pending.renamed g) } (q.renamed g))
      (namedStrand_tick s id_).symm
  | _ =>
    unfold stepBy at taken
    rw [ran] at taken
    cases taken

/-- A row's step is the same step under the other names, where the row at the
frame above the other stack gives the results the names make of the first. -/
theorem Reading.stepRow (h : Reading g (namedStrand g p tests k steps) m n) (R : Names g)
    (empty : ∀ fs, (k fs).isEmpty = fs.isEmpty) (zero : ∀ s, steps s 0 = 0)
    (origins : ∀ st, (namedStrand g p tests k steps st).origin = st.origin) (orders : SameOrders env env')
    (once : (m.strands.map (·.id)).Nodup) (taken : stepBy c env m s = some m') (ready : n.exhausted env' = false)
    (found : m.strand? s = some st) (owes : st.pending = []) (runs : st.mode = .run) (straight : st.redirect = [])
    {a : Frame P} {as : List (Frame P)} {b : Frame Q} {bs : List (Frame Q)} (frames : st.frames = a :: as)
    (stack : k (a :: as) = b :: bs) (origin : b.origin = a.origin) {t : Store} {evs : List RowEvent}
    {ctl : Control P} {ctl' : Control Q}
    (row : execRow st.reach (Code.rowAt c a.point a.act) m.store [] = .ok t evs ctl)
    (row' : execRow st.reach (Code.rowAt d b.point b.act) n.store [] =
      .ok (t.renamed g) (evs.map (RowEvent.renamed g)) ctl')
    (plain : ctl.endsWindow = false ∨ RowUnapplied c m st a as)
    (plain' : ctl'.endsWindow = false ∨ RowUnapplied d n (namedStrand g p tests k steps st) b bs)
    (on : Onward g p k (tests s) env env' m.counts a as b bs ctl ctl') :
    ∃ n', stepBy d env' n s = some n' ∧
      Reading g (namedStrand g p tests k (tick steps s st.steps)) m' n' := by
  have id_ : st.id = s := by simpa using List.find?_some found
  cases ran : stepStrand c env m s with
  | next m₁ es =>
    obtain ⟨live, ⟨st', hit, active⟩, going⟩ := stepStrand_next_shape ran
    obtain rfl : st = st' := Option.some.inj (found.symm.trans hit)
    refine h.allowed (fun _ => rfl) origins orders taken ran ?_
    have found' := (h.strand (fun _ => rfl) s).trans (congrArg (Option.map (namedStrand g p tests k steps)) found)
    rw [stepStrand_row live found active going owes runs,
      InOrder.row_control (st := { st with steps := st.steps + 1 }) frames plain row] at ran
    rw [stepStrand_row (h.ended.trans live) found' active ready (congrArg (List.map (Pending.renamed g)) owes)
        (congrArg (namedMode g p (tests st.id)) runs),
      InOrder.row_control (st := { namedStrand g p tests k steps st with
        steps := (namedStrand g p tests k steps st).steps + 1 }) ((congrArg k frames).trans stack) plain' row',
      accesses_renamed, effects_renamed R]
    have after := (h.ticked once found).afterRow R (RowFormedStep.row_acts row) st.id st.id evs
    have counts : (m.afterRow st.id t evs).counts = m.counts := funext (Machine.afterRow_counts m st.id t evs)
    rw [← counts, ← id_] at on
    obtain ⟨n₁, same, next⟩ := Onward.takes (st := { st with steps := st.steps + 1 }) after R empty
      (fun t => (tick_other fun both => absurd both.2 (Nat.succ_ne_zero _).symm).trans (zero t)) straight
      origin on ran
    refine ⟨n₁, ?_, next⟩
    rw [← same]
    exact congrArg (fun y : Strand Q => applyControl env' (n.afterRow st.id (t.renamed g)
      (evs.map (RowEvent.renamed g))) y b bs ctl' ((RowEvent.accesses evs).map (Access.renamed g))
        (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared)) (namedStrand_tick s id_).symm
  | _ =>
    unfold stepBy at taken
    rw [ran] at taken
    cases taken

end Steps

#print axioms Onward.takes
#print axioms Reading.stepOwed
#print axioms Reading.stepRow

end Kernel.NamedSteps
