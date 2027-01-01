module

public import Whitefoot.CallProof.Climb
public import Whitefoot.CallProof.Members
public import Whitefoot.ConcurrencyProof.HostWaits
public import Whitefoot.OwnProofs.RowSteps
public import Whitefoot.ConcurrencyProof.HeldLive
public import Whitefoot.ConcurrencyProof.MemberLineage.Invariant
public import Whitefoot.ConcurrencyProof.StepUses

/-!
# What an activation was passed, along an execution

The places `PassedTo` speaks of are, for each frame of the activation and of
those begun from it, places outside that frame (`passed_in`): a row, a control
or a guard that reaches one does so under a path of its node. The other facts
here say which steps and frames the climb of `RowClimb.lean` meets: a place a
strand reaches is the one named or a copy (`reached_or_copy`), a creation's
event (`create_event`), and that a frame at a node runs no supplied definition
(`not_supplied`).

Nothing here formalizes a sentence of the specification: it is proof machinery
for the statements of `RowCover.lean`.
-/

@[expose] public section


namespace Kernel.CallProof

attribute [local instance] PointReading.own
set_option allowUnsafeReducibility true
attribute [local reducible] Frame.readAct

section
variable {C P : Type} [Code C P] {c : C} {env : Env} {m n : Machine P}

/-- Each cell a strand's member reaches it reaches as its copy. -/
theorem redirects_copies (reach : Reaches c env (Machine.start c) m) :
    ∀ y ∈ m.strands, ∀ e ∈ y.redirect, ∃ a i, e.2 = copyPlace a i := by
  refine reaches_invariant (fun m : Machine P => ∀ y ∈ m.strands, ∀ e ∈ y.redirect, ∃ a i, e.2 = copyPlace a i)
    ?_ ?_ reach
  · intro y hy e he
    obtain rfl := List.mem_singleton.mp hy
    cases he
  · intro u u' src _ old step y hy e he
    rcases HeldLive.stepRecords step with ⟨x, X, look, _, _, follows, all⟩ | same
    · have over : ∀ e ∈ X.redirect, ∃ a i, e.2 = copyPlace a i := fun e he =>
        old x (List.mem_of_find?_eq_some look) e (follows.same.redirect ▸ he)
      rcases all y hy with was | rfl | new
      · exact old y was e he
      · exact over e he
      · rcases new.copies e he with above | ⟨i, eq⟩
        · rw [Lineage.reachRedirect] at above
          exact over e above
        · exact ⟨_, i, eq⟩
    · exact old y (same ▸ hy) e he

/-- A strand reaches a place as it is named, or as a member's copy of it. -/
theorem reached_or_copy (reach : Reaches c env (Machine.start c) m) {y : Strand P} (hy : y ∈ m.strands) (q : Place) :
    y.reached q = q ∨ CopyRoot (y.reached q).root := by
  unfold Strand.reached Place.redirectBy
  split
  · rename_i cell copy found
    have mem := List.mem_of_find?_eq_some found
    rw [Lineage.reachRedirect] at mem
    obtain ⟨a, i, eq⟩ := redirects_copies reach y hy _ mem
    have eq : copy = copyPlace a i := eq
    right
    rw [eq]
    exact ⟨a, i, rfl⟩
  · exact .inl rfl

/-- A step that makes an access for a strand that waits for no host is that
strand's own. -/
theorem by_strand {src : StepSource} {s : StrandId} (step : stepAt c env m src = some n) (con : src.concerns = s)
    (live : src ≠ .terminate) {x : Strand P} (look : m.strand? s = some x) (no : ¬ HostWaits.Hosting x.mode) :
    stepBy c env m s = some n := by
  cases src with
  | terminate => exact absurd rfl live
  | strand s₀ =>
    obtain rfl : s₀ = s := con
    exact step
  | host s₀ =>
    obtain rfl : s₀ = s := con
    simp only [stepAt] at step
    split at step
    · unfold produceStep at step
      simp only [look] at step
      split at step
      · rename_i mode
        rw [mode] at no
        exact absurd trivial no
      · cases step
    · cases step

/-- The step of a row that ends with a creation records it. -/
theorem create_event (reach : Reaches c env (Machine.start c) m) {s : StrandId} (step : stepBy c env m s = some n)
    {x : Strand P} (look : m.strand? s = some x) {f : Frame P} {fs : List (Frame P)} {store : Store}
    {evs : List RowEvent} {kind : ObjKind} {walk : Owned → List ObjId} {v : Owned} {dest : Place} {next : P}
    (ran : StepUses.Ran c m x f fs store evs (.create kind walk v dest next)) :
    ∃ e ∈ stepEvents m n, e.kind = .create (f.origin, (m.counts f.origin).creations) := by
  have recs := (FrameStep.inv_reaches reach (FrameStep.inv_start c)).record
  have fresh : ∀ o, m.obj? (o, (m.counts o).creations) = none := fun o => by
    have ok := (ObjectPlaces.reachedFacts (ObjectPlaces.stepLaw c) reach).2 (o, (m.counts o).creations) _ (Or.inl rfl)
    refine Classical.byContradiction fun there => ?_
    exact Nat.lt_irrefl _ (ok.bound ((ObjectPlaces.life_ne m _).mpr there))
  obtain ⟨b, es, raw⟩ := stepBy_next step
  obtain ⟨hend, ⟨y, look', active⟩, room⟩ := stepStrand_next_shape raw
  obtain rfl : x = y := Option.some.inj (look.symm.trans look')
  have eq := ReplaySteps.commitOf step raw
  rw [stepStrand_row hend look active room ran.owes ran.mode] at raw
  unfold rowStep at raw
  split at raw
  · cases raw
  rename_i f' callers' frames
  split at raw
  · cases raw
  rename_i store' evs' ctl' row
  obtain ⟨rfl, rfl⟩ := List.cons.inj (ran.frames.symm.trans frames)
  obtain ⟨rfl, rfl, rfl⟩ := RowResult.ok.inj (ran.row.symm.trans row)
  dsimp only at raw
  simp only [rowStamp_create, windowBoundary, WindowStamp.kinds_none] at raw
  have lists := StepUses.row_lists recs x.id store evs (RowEvent.accesses evs)
  have rec' : ((({ m with store } : Machine P).emit x.id (evs.map RowEvent.toEvKind)).noteClaims
      (RowEvent.accesses evs)).record = true := by
    rw [Machine.noteClaims_record, Machine.emit_record]
    exact recs
  have handles : ∀ o, (((({ m with store } : Machine P).emit x.id (evs.map RowEvent.toEvKind)).noteClaims
      (RowEvent.accesses evs)).obj? o).map Obj.handles = (m.obj? o).map Obj.handles := fun o => by
    rw [HeldLive.handles_noteClaims, HeldLive.obj?_emit]
    rfl
  have counts : ∀ o, (((({ m with store } : Machine P).emit x.id (evs.map RowEvent.toEvKind)).noteClaims
      (RowEvent.accesses evs)).counts o) = m.counts o := fun o => by
    rw [Strands.noteClaims_counts, StepWalk.counts_emit]
    rfl
  revert raw
  generalize (({ m with store } : Machine P).emit x.id (evs.map RowEvent.toEvKind)).noteClaims
    (RowEvent.accesses evs) = u at lists rec' handles counts
  intro raw
  simp only [applyControl] at raw
  split at raw <;> try contradiction
  rename_i made
  cases raw
  have absent : u.obj? (f.origin, (u.counts f.origin).creations) = none := by
    have same := handles (f.origin, (u.counts f.origin).creations)
    rw [counts, fresh] at same
    rw [counts]
    exact Option.map_eq_none_iff.mp same
  obtain ⟨⟨w, first, more⟩, _⟩ := StepUses.creation rec' absent made
  obtain ⟨es₁, tr₁, kinds⟩ := lists.trans first
  obtain ⟨es₂, tr₂, _⟩ := more
  have mem : EvKind.create (f.origin, (m.counts f.origin).creations) ∈ es₁.map (·.kind) := by
    rw [kinds, counts]
    simp
  obtain ⟨e, he, is⟩ := List.mem_map.mp mem
  refine ⟨e, ?_, is⟩
  rw [tr₁, List.append_assoc] at tr₂
  have whole : n.trace.toList = m.trace.toList ++ (es₁ ++ es₂) := by
    rw [eq]
    exact tr₂
  rw [StepCounts.stepEvents_append whole]
  exact List.mem_append_left _ he

omit [Code C P] in
/-- The accesses before one of a row leave a store. -/
theorem prefix_store {r : StrandReach} {point : P} {row : Row P} {s s' : Store} {evs : List RowEvent} {ctl : Control P}
    (ok : execRow r row s [] = .ok s' evs ctl) {k : Nat} (lt : k < (RowEvent.accesses evs).length) :
    ∃ now, row.storeBefore r point s k = some now := by
  obtain ⟨_, path⟩ := execRow_induction r row s s' evs ctl ok
    (fun t acc => ∃ next, RowPrefix r row s next t acc)
    ⟨_, .entry⟩ (fun pre move _ _ => ⟨_, .step pre move⟩)
  obtain ⟨_, now, _, _, _, _, _, _, pre, _, len, _⟩ := CutRow.cut_at path lt
  refine ⟨now, ?_⟩
  rw [← len]
  exact pre.storeBefore

/-- The activation a strand's step is made for has a number. -/
theorem actor_allocated (reach : Reaches c env (Machine.start c) m) {y : Strand P} (hy : y ∈ m.strands) {a : ActId}
    (act : y.actor = some a) : FrameStep.Allocated m a := by
  unfold Strand.actor at act
  cases owes : y.pending.findSome? Pending.retires with
  | some b =>
    rw [owes] at act
    obtain rfl : b = a := Option.some.inj act
    obtain ⟨o, mem, is⟩ := List.exists_of_findSome?_eq_some owes
    refine (FrameReach.struct_reaches reach).allocated hy (List.mem_append_right _ (List.mem_filterMap.mpr ⟨o, mem, ?_⟩))
    cases o <;> simp only [Pending.retires, Option.some.injEq, reduceCtorEq] at is
    rw [is]
  | none =>
    rw [owes] at act
    cases frames : y.frames with
    | nil =>
      rw [frames] at act
      cases act
    | cons f rest =>
      rw [frames] at act
      obtain rfl : f.act = a := Option.some.inj act
      exact frame_allocated reach hy (head_framed frames)

omit [Code C P] in
theorem actor_head {y : Strand P} {f : Frame P} {rest : List (Frame P)} (owes : y.pending = [])
    (frames : y.frames = f :: rest) : y.actor = some f.act := by
  unfold Strand.actor
  rw [owes, frames]
  rfl

/-- The frame of an actor that owes nothing. -/
theorem actor_frame {y : Strand P} (owes : y.pending = []) {a : ActId} (act : y.actor = some a) :
    ∃ f rest, y.frames = f :: rest ∧ f.act = a := by
  cases frames : y.frames with
  | nil =>
    unfold Strand.actor at act
    rw [owes, frames] at act
    cases act
  | cons f rest => exact ⟨f, rest, rfl, Option.some.inj ((actor_head owes frames).symm.trans act)⟩

theorem running_actor {s : StrandId} {st : Strand P} {fr : Frame P} (run : RunningFrame c env m s st fr) :
    st.actor = some fr.act := by
  obtain ⟨_, _, _, owes, _, rest, frames⟩ := run
  exact actor_head owes frames

end

/-! ## Places passed -/

section
variable {T C P : Type} [Code C P] {c : C} {env : Env} {r : Realization T P} {ms : Nat → Machine P} {p : Nat}
  {A : ActId} {t : Nat} {q : Place}

theorem _root_.Kernel.PassedTo.root {q' : Place} (h : PassedTo c env r ms p A t q) (e : q'.root = q.root) :
    PassedTo c env r ms p A t q' := by
  unfold PassedTo at h ⊢
  rwa [e]

theorem _root_.Kernel.PassedTo.less {t' : Nat} (h : PassedTo c env r ms p A t q) (le : t' ≤ t) : PassedTo c env r ms p A t' q := by
  refine ⟨h.1, h.2.imp id ?_⟩
  rintro ⟨o, root, op, new⟩
  refine ⟨o, root, fun k => op ?_, fun k => new ?_⟩
  · obtain ⟨t₀, y, h, fn, i, S, le₀, rest⟩ := k
    exact ⟨t₀, y, h, fn, i, S, Nat.le_trans le₀ le, rest⟩
  · obtain ⟨t₀, s, st, x, le₀, rest⟩ := k
    exact ⟨t₀, s, st, x, Nat.le_trans le₀ le, rest⟩

/-- What an activation was passed, those begun from it were passed. -/
theorem _root_.Kernel.PassedTo.under {B : ActId} (h : PassedTo c env r ms p A t q) (from_ : BegunFrom c env ms p A B) :
    PassedTo c env r ms p B t q := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with ⟨d, x, root, no⟩ | ⟨o, root, op, new⟩
  · exact .inl ⟨d, x, root, fun k => no (from_.trans k)⟩
  · refine .inr ⟨o, root, fun k => op ?_, fun k => new ?_⟩
    · obtain ⟨t₀, y, h, fn, i, S, le₀, hy, hh, k, rest⟩ := k
      exact ⟨t₀, y, h, fn, i, S, le₀, hy, hh, from_.trans k, rest⟩
    · obtain ⟨t₀, s, st, x, le₀, step, made, look, act, k⟩ := k
      exact ⟨t₀, s, st, x, le₀, step, made, look, act, from_.trans k⟩

theorem _root_.Kernel.PassedTo.not_own (h : PassedTo c env r ms p A t q) {d : ActId} {x : String} (root : q.root = .binding d x)
    (from_ : BegunFrom c env ms p A d) : False := by
  rcases h.2 with ⟨d', x', root', no⟩ | ⟨o, root', _⟩
  · rw [root] at root'
    cases root'
    exact no from_
  · rw [root] at root'
    cases root'

/-- State of the transfer at an event boundary. A skipped name advances
directly to the suffix. A pending write keeps the value of the read in
the very store in which the write will be attempted. -/
inductive ReturnCursor {P : Type} (st : Strand P) (own : ActId)
    (owner : String → ActId) (names : List String) : Row P → Store → Prop where
  | ready {ns : List String} {u : Store} (left : ∀ x ∈ ns, x ∈ names) :
      ReturnCursor st own owner names (Row.handBackEach own owner ns) u
  | pending {x : String} {ns : List String} {u : Store} {v : Held}
      (mem : x ∈ names) (left : ∀ y ∈ ns, y ∈ names)
      (get : u.get? (st.reached (Place.binding own x)) = some v)
      (keep : HandBack.departing own v = false) :
      ReturnCursor st own owner names
        (.write (Place.binding (owner x) x) v (Row.handBackEach own owner ns)) u

private theorem return_cursor {P : Type} {st : Strand P} {own : ActId}
    {owner : String → ActId} {names : List String} {initial u : Store} {row : Row P} {acc : List RowEvent}
    (pre : RowPrefix st.reach (Row.handBackEach own owner names) initial row u acc) :
    ReturnCursor st own owner names row u := by
  induction pre with
  | entry => exact .ready (fun _ h => h)
  | step _ move ih =>
    cases ih with
    | @ready ns _ left =>
      cases ns with
      | nil => rw [Row.handBackEach] at move; cases move
      | cons x xs =>
        rw [Row.handBackEach] at move
        cases move with
        | @read _ _ _ _ v eq _ get =>
          subst eq
          have tail : ∀ y ∈ xs, y ∈ names := fun y h => left y (List.mem_cons_of_mem _ h)
          by_cases skip : HandBack.departing own v = true
          · simp only [ite_eq_left skip]
            exact .ready tail
          · simp only [ite_eq_right skip]
            exact .pending (left x List.mem_cons_self) tail get (Bool.eq_false_iff.mpr skip)
    | pending _ left _ _ =>
      cases move
      exact .ready left

/-- The physical write at index n, including the prefix, the actual
receiver after redirection, and any binding event after the access. -/
def ReturnPut {P : Type} (st : Strand P) (own : ActId) (owner : String → ActId)
    (names : List String) (initial : Store) (events : List RowEvent) (n : Nat) (a : Access) (u : Store) : Prop :=
  ∃ x ∈ names, ∃ v ns acc after rest,
    RowPrefix st.reach (Row.handBackEach (P := P) own owner names) initial
      (.write (Place.binding (owner x) x) v (Row.handBackEach own owner ns)) u acc ∧
    (RowEvent.accesses acc).length = n ∧
    u.get? (st.reached (Place.binding own x)) = some v ∧ HandBack.departing own v = false ∧
    a = { kind := .write, place := st.reached (Place.binding (owner x) x) } ∧
    a.place = Place.binding (owner x) x ∧
    u.put a.place (some v) = some after ∧
    events = (acc ++ RowEvent.ofWrite a a.place v) ++ rest

/-- A passed event cannot be a private read, even on a strand with
redirects. At the receiver and its ancestors this write is local too. -/
theorem passed_return {s : StrandId} {st : Strand P} {fr : Frame P}
    {owner : String → ActId} {names : List String} {store : Store} {evs : List RowEvent}
    {n : Nat} {a : Access} (run : RunningFrame c env (ms t) s st fr)
    (shape : Code.rowAt c fr.point fr.act = Row.handBackEach fr.act owner names)
    (trace : execRow st.reach (Row.handBackEach (P := P) fr.act owner names) (ms t).store [] =
      .ok store evs (.ret []))
    (hit : (RowEvent.accesses evs)[n]? = some a)
    (passed : PassedTo c env r ms p fr.act t a.place) :
    ∃ u, rowStoreBefore c (ms t) st fr n = some u ∧
      ReturnPut st fr.act owner names (ms t).store evs n a u := by
  obtain ⟨_, path⟩ := execRow_induction _ _ _ _ _ _ trace
    (fun u acc => ∃ next, RowPrefix st.reach (Row.handBackEach (P := P) fr.act owner names)
      (ms t).store next u acc) ⟨_, .entry⟩ (fun pre move _ _ => ⟨_, .step pre move⟩)
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hit
  obtain ⟨row, u, acc, b, added, next, after, rest, pre, move, len, all⟩ := CutRow.cut_at path lt
  rw [all, RowEvent.accesses_append, RowEvent.accesses_append, move.one_access,
    List.append_assoc, ← len, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hit
  have same : b = a := Option.some.inj (show some b = some a from hit)
  subst b
  have actual : ∀ d x, a.place = st.reached (Place.binding d x) → a.place = Place.binding d x := by
    intro d x eq
    rcases reached_or_copy run.1 (running_mem run).1 (Place.binding d x) with orig | copy
    · exact eq.trans orig
    · rw [← eq] at copy
      exact (passed.1 copy).elim
  refine ⟨u, ?_, ?_⟩
  · change (Code.rowAt c fr.point fr.act).storeBefore st.reach fr.point (ms t).store n = some u
    rw [shape, ← len]
    exact pre.storeBefore
  cases return_cursor (st := st) pre with
  | @ready ns _ left =>
    cases ns with
    | nil => rw [Row.handBackEach] at move; cases move
    | cons x xs =>
      rw [Row.handBackEach] at move
      cases move with
      | read eq _ _ =>
        have root := actual fr.act x (congrArg Access.place eq)
        exact (passed.not_own (congrArg Place.root root) .self).elim
  | @pending x ns _ v mem _ get keep =>
    cases move with
    | write eq _ put =>
      exact ⟨x, mem, v, ns, acc, after, rest, pre, len, get, keep, eq,
        actual (owner x) x (congrArg Access.place eq), put, all⟩

/-- The receiver and every activation above it see a local binding.
A layer that still sees a passed place must be below or outside it. -/
theorem ReturnPut.receiver {st : Strand P} {own : ActId} {owner : String → ActId}
    {names : List String} {initial u : Store} {events : List RowEvent} {n : Nat} {a : Access}
    (put : ReturnPut st own owner names initial events n a u)
    (passed : PassedTo c env r ms p A t a.place) :
    ∃ x ∈ names, a.place = Place.binding (owner x) x ∧ ¬ BegunFrom c env ms p A (owner x) := by
  obtain ⟨x, mem, _, _, _, _, _, _, _, _, _, _, place, _⟩ := put
  exact ⟨x, mem, place, fun below => passed.not_own (congrArg Place.root place) below⟩

/-- A place passed is a binding's or an object's state. -/
theorem _root_.Kernel.PassedTo.kind (h : PassedTo c env r ms p A t q) :
    (∃ d x, q.root = .binding d x) ∨ ∃ o, q.root = .state o := by
  rcases h.2 with ⟨d, x, root, _⟩ | ⟨o, root, _⟩
  · exact .inl ⟨d, x, root⟩
  · exact .inr ⟨o, root⟩

theorem _root_.Kernel.PassedTo.unfrozen (h : PassedTo c env r ms p A t q) : q.root.isFrozen = false := by
  rcases h.kind with ⟨_, _, eq⟩ | ⟨_, eq⟩ <;> rw [eq] <;> rfl

/-- A frame begun from the activation reaches a place that was passed outside
itself (`PassedIn`). -/
theorem passed_in (h : PassedTo c env r ms p A t q) {t' : Nat} (le : t' ≤ t) {y : Strand P} {fr : Frame P}
    (hy : y ∈ (ms t').strands) (hh : fr ∈ y.frames) (from_ : BegunFrom c env ms p A fr.act) {fn : String} {i : Nat}
    (site : r.site fr.point = some (fn, i)) {S : Store}
    (how : S = (ms t').store ∨ ∃ n, rowStoreBefore c (ms t') y fr n = some S) :
    PassedIn (r.states fn i).openedNames S fr.act q := by
  rcases h.2 with ⟨d, x, root, no⟩ | ⟨o, root, op, _⟩
  · exact .inl ⟨d, x, root, fun e => no (e ▸ from_)⟩
  · exact .inr ⟨o, root, fun k => op ⟨t', y, fr, fn, i, S, le, hy, hh, from_, site, how, k⟩⟩

end

/-! ## The functions activations are of -/

section
variable {T K C P : Type} [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] {prog : Prog T K} {c : C}
  {r : Realization T P} {env : Env} {ms : Nat → Machine P} {p : Nat}

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
/-- An activation that a step begins is of one function. -/
theorem Began.same (run : RunTo c env ms p) {j n n' : Nat} {s : StrandId} {st : Strand P} {g : Frame P} {act : ActId}
    {fn fn' : String} (begins : BeginsAt c env (ms j) s st g (ms (j + 1)) act) (lt : j < p)
    (h : Began prog r c env ms n act fn) (le : n ≤ p) (h' : Began prog r c env ms n' act fn') (le' : n' ≤ p) :
    fn = fn' := by
  rcases h.how with first | ⟨_, _, _, _, _, _, _, _, _, begins₁, at₁, _, node, lt₁, eq⟩ |
      ⟨_, _, _, _, _, _, _, begins₁, at₁, _, node, lt₁⟩
  · exact absurd first (begun_not_first run begins lt)
  · rw [eq, Began.callee run begins₁ (Nat.lt_of_lt_of_le lt₁ le) at₁ node le' h']
  · exact Began.launched run h' begins₁ (Nat.lt_of_lt_of_le lt₁ le) at₁ node le'

/-- A supplied definition's activation is of a function with no body. -/
theorem supplied_of (run : RunTo c env ms p) (laid : Laid prog c r) (paths : PathsResolveByStep prog r)
    {act : ActId} (h : SuppliedRun r ms p act) :
    ∃ t ≤ p, ∃ fn f, Began prog r c env ms t act fn ∧ prog.fn? fn = some f ∧ f.body = none := by
  obtain ⟨t, le, y, hy, h, hh, rfl, fn', supplied⟩ := h
  obtain ⟨fn, here, began⟩ := (laid.frames_known paths.selfTail run t le y hy).1 h hh
  cases here with
  | node _ _ site _ =>
    rw [laid.supplied.1 h.point (by rw [supplied]; simp)] at site
    cases site
  | ended last =>
    rw [(laid.members.1 _ _ last).2.1] at supplied
    cases supplied
  | supplied hf none_ _ _ => exact ⟨t, le, fn, _, began, hf, none_⟩

/-- An activation with a frame at a node runs no supplied definition. -/
theorem not_supplied (run : RunTo c env ms p) (laid : Laid prog c r) (paths : PathsResolveByStep prog r) {j : Nat}
    {s : StrandId} {st : Strand P} {g : Frame P} {act : ActId} (begins : BeginsAt c env (ms j) s st g (ms (j + 1)) act)
    (lt : j < p) {t : Nat} (le : t ≤ p) {s' : StrandId} {st' : Strand P} {fr : Frame P}
    (running : RunningFrame c env (ms t) s' st' fr) (is : fr.act = act) {fn : String} {i : Nat} {f : Fn T K}
    {b : BodyView T} (at_ : AtNode prog r fr.point fn i f b) : ¬ SuppliedRun r ms p act := by
  intro h
  obtain ⟨t', le', fn', f', began, hf, none_⟩ := supplied_of run laid paths h
  have mine := (laid.began paths.selfTail (run.before le) running at_.site).1
  rw [is] at mine
  obtain rfl := Began.same run begins lt mine le began le'
  obtain rfl := Option.some.inj (hf.symm.trans at_.fn)
  rw [at_.body] at none_
  cases none_

/-- The frame that began an activation is at a node its function's body reaches. -/
theorem beginner (run : RunTo c env ms p) (laid : Laid prog c r) (paths : PathsResolveByStep prog r) {j : Nat}
    {s : StrandId} {st : Strand P} {g : Frame P} {act : ActId} (begins : BeginsAt c env (ms j) s st g (ms (j + 1)) act)
    (lt : j < p) : ∃ gn k gf gb, AtNode prog r g.point gn k gf gb ∧ k ∈ reachableVertices gb := by
  obtain ⟨y, hy, h, hh, rfl⟩ := begins.begun
  obtain ⟨fn, _, began⟩ := (laid.frames_known paths.selfTail run (j + 1) lt y hy).1 h hh
  rcases began.how with first | ⟨_, _, _, _, _, _, _, _, _, begins₁, at₁, reached, _, lt₁, _⟩ |
      ⟨_, _, _, _, _, _, _, begins₁, at₁, reached, _, lt₁⟩
  · exact absurd first (begun_not_first run begins lt)
  · obtain ⟨_, _, rfl⟩ := begins_once run begins lt begins₁ (Nat.lt_of_lt_of_le lt₁ lt)
    exact ⟨_, _, _, _, at₁, reached⟩
  · obtain ⟨_, _, rfl⟩ := begins_once run begins lt begins₁ (Nat.lt_of_lt_of_le lt₁ lt)
    exact ⟨_, _, _, _, at₁, reached⟩

/-- A supplied definition's activation was begun at a call. -/
theorem supplied_call (run : RunTo c env ms p) (laid : Laid prog c r) (paths : PathsResolveByStep prog r) {j : Nat}
    {s : StrandId} {st : Strand P} {g : Frame P} {act : ActId} (begins : BeginsAt c env (ms j) s st g (ms (j + 1)) act)
    (lt : j < p) (h : SuppliedRun r ms p act) {gn : String} {k : Nat} {gf : Fn T K} {gb : BodyView T}
    (at_ : AtNode prog r g.point gn k gf gb) : ∃ site, (gb.node k).callSite? = some site := by
  cases node : (gb.node k).callSite? with
  | some site => exact ⟨site, rfl⟩
  | none =>
    obtain ⟨t, le, fn, f, began, hf, none_⟩ := supplied_of run laid paths h
    obtain rfl := Began.launched run began begins lt at_ node le
    obtain rfl := Option.some.inj (hf.symm.trans at_.fn)
    rw [at_.body] at none_
    cases none_

/-- A running frame that runs no supplied definition is at a node, or its row
hands back references and returns without results. -/
theorem at_row (run : RunTo c env ms p) (laid : Laid prog c r) (paths : PathsResolveByStep prog r) {t : Nat}
    (le : t ≤ p) {s : StrandId} {st : Strand P} {fr : Frame P} (running : RunningFrame c env (ms t) s st fr)
    (no : ¬ SuppliedRun r ms p fr.act) :
    (∃ fn i f b, AtNode prog r fr.point fn i f b ∧ i ∈ reachableVertices b) ∨
      ∀ store evs ctl, execRow st.reach (Code.rowAt c fr.point fr.act) (ms t).store [] = .ok store evs ctl →
        (∃ name owner names, r.memberEnd fr.point = some name ∧
          Code.rowAt c fr.point fr.act = Row.handBackEach fr.act owner names ∧
          execRow st.reach (Row.handBackEach (P := P) fr.act owner names) (ms t).store [] =
            .ok store evs (.ret [])) ∧ ctl = .ret [] := by
  obtain ⟨hy, hh⟩ := running_mem running
  obtain ⟨fn, here, _⟩ := (laid.frames_known paths.selfTail run t le st hy).1 fr hh
  cases here with
  | node hf hb site reached => exact .inl ⟨_, _, _, _, ⟨site, hf, hb⟩, reached⟩
  | ended last =>
    right
    intro store evs ctl ok
    have shape := (laid.members.1 _ _ last).2.2.2 fr.act
    have returned := shape.ends.exec ok
    obtain ⟨owner, names, eq⟩ := shape
    rw [eq, returned] at ok
    exact ⟨⟨_, owner, names, last, eq, ok⟩, returned⟩
  | supplied _ _ _ is => exact absurd ⟨t, le, st, hy, fr, hh, rfl, _, is⟩ no

end
end Kernel.CallProof
