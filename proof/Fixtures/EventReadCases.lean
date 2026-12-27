import Whitefoot.OwnProofs.ReadsTyped
import Whitefoot.WalkTests

/-!
# Showing `EventReadsTyped` at one read of a run

`EventReadsTyped` is open (#1925), so it needs evidence that its conditions
are met where a program runs. `RowRead` and `GuardRead` say of one read of a
row, and of one read of a guard, that every condition the statement takes
holds there and that its conclusion does too. `row_read` and `guard_read`
prove them, without the statement, at a machine a realized run reaches, from
tests a kernel evaluates: that the machine's row makes the read
(`rowReadAt`), that its reference variables hold no run (`plainRefs`), and
that the value read is of the kind the statement gives (`admitsB`).
`EventReads.lean` applies them to two programs.
-/

namespace Probe.EventReads

open Kernel Kernel.ReadsTyped AttemptsRealized

/-! ## What is shown -/

section
variable {P T : Type} [DecidableEq T]

/-- `EventReadsTyped` at one read of a row: its conditions, and its conclusion
with the kind `κ`. Where `taken` is true, the event has consumed a value
before the read. -/
structure RowRead (d : RowSite P T) (κ : Kind T) (taken : Bool) : Prop where
  entered : d.Entered
  judged : d.Judged
  ordinary : d.node.transfers = false
  read : ∃ (pre post : List (Ev T)) (e : Ev T) (left right : List (SAccess T)) (sa : SAccess T) (r : StrandReach)
    (row row' : Row P) (s u : Store) (trace : History) (prior acc : List RowEvent) (a : Access)
    (holding : List ObjId) (h : Held),
    d.node.evs = pre ++ e :: post ∧ BoundaryFacts d pre s trace prior ∧
    evAccesses (keyWidths d.val) d.context (d.after pre) pre.length e = left ++ sa :: right ∧ sa.kind ≠ .write ∧
    EventMoves d r row s prior left row' u acc ∧ Makes d u acc a sa ∧ a.defined u holding = true ∧
    u.get? a.place = some h ∧ (taken = true → ∃ x ∈ left, x.kind = .consume) ∧
    accessKind d.context d.runs sa = some κ ∧ κ.admits d.tc h

/-- `EventReadsTyped` at one read of the guard of the statement a node begins. -/
structure GuardRead (d : RowSite P T) (κ : Kind T) : Prop where
  entered : d.Entered
  read : ∃ (x : String) (p : RPlace T) (guard : List (RPlace T)) (t : T) (o : ObjId) (sa : SAccess T) (q : Place)
    (h : Held),
    d.node.evs = [.atomicBegin x p guard] ∧ d.entry.root? (.binding d.f.act x) = some (.ref ⟨.state o, []⟩ []) ∧
    d.b.decl? x = some (t, .ref) ∧ d.types d.entry (.state o) = some t ∧
    holdsFitExcept d.tc d.entry t ⟨.state o, []⟩ [] = true ∧ RefsKinded d.tc d.b d.runs d.entry d.f.act ∧
    sa ∈ guardReads (keyWidths d.val) d.context d.input d.node ∧ Makes d d.entry [] { kind := .read, place := q } sa ∧
    ({ kind := .read, place := q } : Access).defined d.entry [o] = true ∧ d.entry.get? q = some h ∧
    accessKind d.context d.runs sa = some κ ∧ κ.admits d.tc h

/-! ## The tests -/

/-- Whether a held value is of a kind. -/
def admitsB (tc : TypeCells T) : Kind T → Held → Bool
  | .value t, .owned v => fitsTy tc t v
  | .ref, .ref _ _ => true
  | _, _ => false

omit [DecidableEq T] in
theorem admitsB_sound {tc : TypeCells T} {κ : Kind T} {h : Held} (ok : admitsB tc κ h = true) : κ.admits tc h := by
  cases κ <;> cases h <;> first | exact ok | trivial | cases ok

/-- Whether each reference variable of a body with no parameters by reference
that a store holds a value in holds a reference to one place. -/
def plainRefs (b : Body T) (s : Store) (act : ActId) : Bool :=
  (b.params.all fun p => p.2.2 != .ref) && b.locals.all fun x =>
    x.2.2 != .ref || match s.root? (.binding act x.1) with
      | some (.ref _ _) | none => true
      | _ => false

omit [DecidableEq T] in
theorem plainRefs_kinded {tc : TypeCells T} {b : Body T} {s : Store} {act : ActId} (ok : plainRefs b s act = true) :
    RefsKinded tc b (fun _ => none) s act := by
  unfold plainRefs at ok
  obtain ⟨params, locals⟩ := Bool.and_eq_true_iff.mp ok
  intro x κ h kind reference held
  unfold bindingKind at kind
  by_cases arg : isArgName x = true
  · simp only [arg, ↓reduceIte, Option.bind_eq_some_iff, Option.map_eq_some_iff] at kind
    obtain ⟨i, _, p, at_, rfl⟩ := kind
    have own := List.all_eq_true.mp params p (List.mem_of_getElem? at_)
    obtain ⟨y, t, mode⟩ := p
    cases mode with
    | own => rcases reference with r | ⟨_, r⟩ <;> simp at r
    | ref => simp at own
  · simp only [arg, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at kind
    obtain ⟨⟨t, mode⟩, decl, rfl⟩ := kind
    cases mode with
    | own => rcases reference with r | ⟨_, r⟩ <;> simp at r
    | ref =>
      unfold Body.decl? at decl
      obtain ⟨⟨y, u, mode⟩, found, eq⟩ := Option.map_eq_some_iff.mp decl
      simp only [Prod.mk.injEq] at eq
      obtain ⟨rfl, rfl⟩ := eq
      have name : y = x := by simpa using List.find?_some found
      subst name
      rcases List.mem_append.mp (List.mem_of_find?_eq_some found) with mem | mem
      · have own := List.all_eq_true.mp params _ mem
        simp at own
      · have one := List.all_eq_true.mp locals _ mem
        simp only [bne_self_eq_false, Bool.false_or, held] at one
        cases h with
        | ref _ _ => exact trivial
        | owned _ => simp at one
        | range _ _ _ => simp at one

/-- A point of a row's execution: what is left of the row, the store and the
records. -/
abbrev Cut (P : Type) := Row P × Store × List RowEvent

/-- One access further, where it is defined. -/
def advance (r : StrandReach) : Cut P → Option (Cut P)
  | (.read p k, s, acc) =>
    let a : Access := { kind := .read, place := p.redirectBy r.redirect }
    if a.defined s r.holding then
      match s.get? a.place with
      | some v => some (k v, s, acc ++ [.access a none])
      | none => none
    else none
  | (.consume p k mark, s, acc) =>
    let a : Access := { kind := .consume, place := p.redirectBy r.redirect, updateTarget := mark }
    if a.defined s r.writeHolding then
      match s.get? a.place with
      | some v =>
        match s.put a.place none with
        | some t => some (k v, t, acc ++ [.access a (if mark then some v else none)])
        | none => none
      | none => none
    else none
  | (.write p v next, s, acc) =>
    let a : Access := { kind := .write, place := p.redirectBy r.redirect }
    if a.defined s r.writeHolding then
      match s.put a.place (some v) with
      | some t => some (next, t, acc ++ RowEvent.ofWrite a a.place v)
      | none => none
    else none
  | (.claim p u k, s, acc) =>
    let a : Access := { kind := .write, place := p.redirectBy r.redirect, claim := true }
    if a.defined s r.writeHolding then
      match s.get? a.place with
      | some old =>
        (match u old with | none => some s | some v => s.put a.place (some v)).map fun t =>
          (k old, t, acc ++ [RowEvent.access a (u old)])
      | none => none
    else none
  | _ => none

theorem advance_moves {r : StrandReach} {row next : Row P} {s t : Store} {acc acc' : List RowEvent}
    (h : advance r (row, s, acc) = some (next, t, acc')) :
    ∃ a added, acc' = acc ++ added ∧ RowAdvance r row s a added next t := by
  cases row with
  | read p k =>
    unfold advance at h
    dsimp only at h
    split at h
    · rename_i defined
      split at h
      · rename_i v got
        cases h
        exact ⟨_, _, rfl, .read rfl defined got⟩
      · cases h
    · cases h
  | consume p k mark =>
    unfold advance at h
    dsimp only at h
    split at h
    · rename_i defined
      split at h
      · rename_i v got
        split at h
        · rename_i t' put
          cases h
          exact ⟨_, _, rfl, .consume rfl defined got put⟩
        · cases h
      · cases h
    · cases h
  | write p v next' =>
    unfold advance at h
    dsimp only at h
    split at h
    · rename_i defined
      split at h
      · rename_i t' put
        cases h
        exact ⟨_, _, rfl, .write rfl defined put⟩
      · cases h
    · cases h
  | claim p u k =>
    unfold advance at h
    dsimp only at h
    split at h
    · rename_i defined
      split at h
      · rename_i old got
        obtain ⟨t', put, eq⟩ := Option.map_eq_some_iff.mp h
        cases eq
        cases hu : u old <;> rw [hu] at put <;> exact ⟨_, _, rfl, .claim rfl defined got hu put⟩
      · cases h
    · cases h
  | outside why => simp [advance] at h
  | finish ctl => simp [advance] at h

theorem advance_of {r : StrandReach} {row next : Row P} {s t : Store} {a : Access} {added acc : List RowEvent}
    (move : RowAdvance r row s a added next t) : advance r (row, s, acc) = some (next, t, acc ++ added) := by
  cases move with
  | read ha hd hg => subst ha; unfold advance; simp only [hd, hg, ↓reduceIte]
  | consume ha hd hg hp => subst ha; unfold advance; simp only [hd, hg, hp, ↓reduceIte]
  | write ha hd hp => subst ha; unfold advance; simp only [hd, hp, ↓reduceIte]
  | claim ha hd hg hu hp =>
    subst ha
    unfold advance
    simp only [hd, hg, hu, ↓reduceIte]
    refine Option.map_eq_some_iff.mpr ⟨_, ?_, rfl⟩
    rw [← hp]
    cases ‹Option Held› <;> rfl

/-- A row's execution after its first `n` accesses. -/
def cutAt (r : StrandReach) (row : Row P) (s : Store) : Nat → Option (Cut P)
  | 0 => some (row, s, [])
  | n + 1 => (cutAt r row s n).bind (advance r)

theorem cutAt_path {r : StrandReach} {start : Row P} {initial : Store} :
    ∀ {n : Nat} {row : Row P} {s : Store} {acc : List RowEvent}, cutAt r start initial n = some (row, s, acc) →
      RowPrefix r start initial row s acc ∧ (RowEvent.accesses acc).length = n
  | 0, _, _, _, h => by
    have h : some (start, initial, []) = some _ := h
    cases h
    exact ⟨.entry, rfl⟩
  | n + 1, _, _, _, h => by
    have h : (cutAt r start initial n).bind (advance r) = some _ := h
    obtain ⟨⟨row, s, acc⟩, before, step⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨path, count⟩ := cutAt_path before
    obtain ⟨a, added, rfl, move⟩ := advance_moves step
    exact ⟨path.step move, by rw [count_step acc move, count]⟩

theorem cutAt_of {r : StrandReach} {start row : Row P} {initial s : Store} {acc : List RowEvent}
    (path : RowPrefix r start initial row s acc) : ∃ n, cutAt r start initial n = some (row, s, acc) := by
  induction path with
  | entry => exact ⟨0, rfl⟩
  | step _ move ih =>
    obtain ⟨n, before⟩ := ih
    exact ⟨n + 1, by rw [cutAt, before]; exact advance_of move⟩

/-- Whether the store has plain reference variables (`plainRefs`) at a point of a
row's execution and after each access from there, of which there are fewer than
the bound. -/
def plainFrom (b : Body T) (act : ActId) (r : StrandReach) : Nat → Cut P → Bool
  | 0, _ => false
  | n + 1, x =>
    plainRefs b x.2.1 act &&
      match advance r x with
      | some y => plainFrom b act r n y
      | none => true

/-- `plainFrom` from the start of a row that makes fewer than `N` accesses. -/
def plainThroughout (b : Body T) (act : ActId) (r : StrandReach) (start : Row P) (initial : Store) (N : Nat) : Bool :=
  plainFrom b act r N (start, initial, [])

omit [DecidableEq T] in
theorem plainFrom_cut {b : Body T} {act : ActId} {r : StrandReach} {start : Row P} {initial : Store} {N : Nat}
    (ok : plainThroughout b act r start initial N = true) :
    ∀ (n : Nat) (x : Cut P), cutAt r start initial n = some x → ∃ k, plainFrom b act r k x = true
  | 0, x, h => by
    have h : some (start, initial, []) = some x := h
    cases h
    exact ⟨N, ok⟩
  | n + 1, x, h => by
    have h : (cutAt r start initial n).bind (advance r) = some x := h
    obtain ⟨y, before, step⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k, at_⟩ := plainFrom_cut ok n y before
    cases k with
    | zero => cases at_
    | succ k =>
      unfold plainFrom at at_
      have rest := (Bool.and_eq_true_iff.mp at_).2
      rw [step] at rest
      exact ⟨k, rest⟩

omit [DecidableEq T] in
theorem plain_at {tc : TypeCells T} {b : Body T} {act : ActId} {r : StrandReach} {start row : Row P}
    {initial s : Store} {acc : List RowEvent} {N : Nat} (ok : plainThroughout b act r start initial N = true)
    (path : RowPrefix r start initial row s acc) : RefsKinded tc b (fun _ => none) s act := by
  obtain ⟨n, at_⟩ := cutAt_of path
  obtain ⟨k, plain⟩ := plainFrom_cut ok n _ at_
  cases k with
  | zero => cases plain
  | succ k =>
    unfold plainFrom at plain
    exact plainRefs_kinded (Bool.and_eq_true_iff.mp plain).1

end

/-! ## A read of a row -/

section
variable {C P T : Type} [Code C P] [DecidableEq T]

/-- Whether strand `s` at `m` runs the row of a node, which completes in fewer
than `N` accesses with no claim, whose access `n` reads or consumes a value of
the kind `κ`. With `taken`, the node has one event and it consumes a value
before that access. -/
def rowReadAt (R : Realized C P T) (at_ : Nat × Nat) (s : StrandId) (n N : Nat) (κ : Kind T) (taken : Bool)
    (m : Machine P) : Bool :=
  m.ended.isNone &&
  match m.strand? s with
  | none => false
  | some st =>
    st.pending.isEmpty && (match st.mode with | .run => true | _ => false) &&
    match st.frames with
    | [] => false
    | f :: _ =>
      match nodeAt? R.tc R.prog R.pr at_.1 at_.2 with
      | none => false
      | some (c, a, node) =>
        let row := Code.rowAt R.code f.point f.act
        let kw := keyWidths (R.val m f)
        decide (R.nodeOf f.point = some at_) && !node.transfers &&
        (match execRow st.reach row m.store [] with
          | .ok _ evs _ => evs.all (fun | RowEvent.access x _ => !x.claim | _ => true)
          | .stuck _ => false) &&
        plainThroughout c.body f.act st.reach row m.store N &&
        (!taken || decide (node.evs.length = 1) &&
          ((nodeAccesses kw c a node.evs).take n).any fun x => decide (x.kind = .consume)) &&
        match cutAt st.reach row m.store n, (nodeAccesses kw c a node.evs)[n]? with
        | some (row', u, _), some sa =>
          decide (sa.kind ≠ .write) && decide (accessKind c (fun _ => none) sa = some κ) &&
          (match row'.attempt st.reach with
            | .access x _ => x.defined u st.reach.holding &&
              (match u.get? x.place with
                | some h => admitsB R.tc κ h
                | none => false)
            | _ => false)
        | _, _ => false

/-- `RowRead` holds where the test does. -/
theorem row_read {R : Realized C P T} {m : Machine P} {at_ : Nat × Nat} {s : StrandId} {n N : Nat} {κ : Kind T}
    {taken : Bool} (reached : R.run.Reached m) (transfers : transfersFollowTailCalls R.prog = true)
    (named : programPlacesNamed R.tc R.pr R.prog = true) (ok : rowReadAt R at_ s n N κ taken m = true) :
    ∃ d : RowSite P T, d.entry = m.store ∧ (d.fn, d.j) = at_ ∧ RowRead d κ taken := by
  unfold rowReadAt at ok
  obtain ⟨live, ok⟩ := Bool.and_eq_true_iff.mp ok
  have live : m.ended = none := Option.isNone_iff_eq_none.mp live
  cases look : m.strand? s with
  | none => rw [look] at ok; cases ok
  | some st =>
  rw [look] at ok
  dsimp only at ok
  obtain ⟨idle, ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨none_, run⟩ := Bool.and_eq_true_iff.mp idle
  have none_ : st.pending = [] := List.isEmpty_iff.mp none_
  have run : st.mode = .run := by
    split at run
    · assumption
    · cases run
  cases frames : st.frames with
  | nil => rw [frames] at ok; cases ok
  | cons f fs =>
  rw [frames] at ok
  dsimp only at ok
  cases found : nodeAt? R.tc R.prog R.pr at_.1 at_.2 with
  | none => rw [found] at ok; cases ok
  | some cell =>
  obtain ⟨c, a, node⟩ := cell
  rw [found] at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨point, ordinary⟩, ends⟩, plain⟩, took⟩, ok⟩ := ok
  have point : R.nodeOf f.point = some at_ := of_decide_eq_true point
  have running : R.run.Running m s st f :=
    Realized.run_running.mpr ⟨Realized.run_at.mp reached.2.2.1, live, look, none_, run, fs, frames⟩
  obtain ⟨fn, j, b, node', input, point', body, atNode, state⟩ := RowPart.node_of reached running
  change R.nodeOf f.point = some (fn, j) at point'
  change R.prog[fn]? = some b at body
  change R.stateAt fn j = some input at state
  rw [point] at point'
  obtain rfl := Option.some.inj point'
  have there : nodeAt? R.tc R.prog R.pr fn j = some (ctxAt R.tc (R.pr fn) b j, input, node') := by
    simp [nodeAt?, body, Realized.ins_of_stateAt body state, atNode, ctxAt]
  have same := there.symm.trans found
  simp only [Option.some.injEq, Prod.mk.injEq] at same
  obtain ⟨rfl, rfl, rfl⟩ := same
  cases exec : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] with
  | stuck why => rw [exec] at ends; cases ends
  | ok store evs ctl =>
  rw [exec] at ends
  have claimless : ∀ x v, RowEvent.access x v ∈ evs → x.claim = false := fun x v mem => by
    simpa using List.all_eq_true.mp ends _ mem
  cases cutHere : cutAt st.reach (Code.rowAt R.code f.point f.act) m.store n with
  | none => rw [cutHere] at ok; cases ok
  | some cell =>
  obtain ⟨row', u, acc⟩ := cell
  cases index : (nodeAccesses (keyWidths (R.val m f)) (ctxAt R.tc (R.pr fn) b j) input node'.evs)[n]? with
  | none => rw [cutHere, index] at ok; cases ok
  | some sa =>
  rw [cutHere, index] at ok
  dsimp only at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨reads, kind⟩, ok⟩ := ok
  have reads : sa.kind ≠ .write := of_decide_eq_true reads
  have kind : accessKind (ctxAt R.tc (R.pr fn) b j) (fun _ => none) sa = some κ := of_decide_eq_true kind
  obtain ⟨path, count⟩ := cutAt_path cutHere
  obtain ⟨callers, top⟩ := running.2.2.2.2.2
  let d : RowPart C P T := {
    R := R.run, m, strand := s, st, f, fn, j, b, node := node', input, row := row', store := u, events := acc, reached, running,
    point, body, atNode, state, path
    attempts := attempts_of_realized R.run reached running point there exec claimless
    agrees := (SharesKept.agrees_top (allAgree_of_agreeing returnAgrees R.run m reached).agree running top point body
      state).1
    shared := SeqRun.shares_of_running (allAgree_of_agreeing returnAgrees R.run m reached).share running point body state
    history := allAgree_of_agreeing returnAgrees R.run m reached }
  have ordinary : d.node.transfers = false := by simpa using ordinary
  have made : d.made = n := count
  cases starts : row'.attempt st.reach with
  | finish => rw [starts] at ok; cases ok
  | outside why => rw [starts] at ok; cases ok
  | access x value =>
  rw [starts] at ok
  dsimp only at ok
  obtain ⟨defined, ok⟩ := Bool.and_eq_true_iff.mp ok
  cases got : u.get? x.place with
  | none => rw [got] at ok; cases ok
  | some h =>
  rw [got] at ok
  have index' : (nodeAccesses d.widths d.context d.input d.node.evs)[d.made]? = some sa := by rw [made]; exact index
  obtain ⟨claims, sa', next, matched, held, _⟩ := d.next (a := x) (value := value) starts
  rw [index'] at next
  obtain rfl := Option.some.inj next
  have refs : ∀ (row : Row P) (v : Store) (acc : List RowEvent),
      RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row v acc →
        RefsKinded d.R.tc d.b (fun _ => none) v d.f.act := fun _ _ _ path => plain_at plain path
  obtain ⟨pre, e, post, left, right, row₀, s₀, acc₀, trace, split, size, facts, inside, moves⟩ :=
    event_stands d partBoundariesHold transfers named refs ordinary index'
  refine ⟨site d (fun _ => none), rfl, rfl, entered d _ transfers named, answered d _, ordinary, pre, post, e, left, right,
    sa, st.reach, row₀, row', s₀, u, trace, acc₀, acc, x, st.reach.holding, h, split, facts, inside, reads, moves,
    ⟨claims, matched, held⟩, defined, got, fun yes => ?_, kind, admitsB_sound ok⟩
  -- the event is the node's only one, so its accesses before the read are the node's
  subst yes
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at took
  obtain ⟨one, took⟩ := took
  have one : d.node.evs.length = 1 := of_decide_eq_true one
  rw [split, List.length_append, List.length_cons] at one
  have first : pre = [] := List.eq_nil_of_length_eq_zero (by omega)
  have last : post = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst first last
  have all : nodeAccesses d.widths d.context d.input d.node.evs = left ++ sa :: right := by
    rw [split]
    unfold nodeAccesses
    rw [List.nil_append, nodeAccessesFrom, nodeAccessesFrom, List.append_nil]
    exact inside
  have size : n = left.length := (made.symm.trans size).trans (Nat.zero_add _)
  obtain ⟨y, mem, consumes⟩ := List.any_eq_true.mp took
  have mem : y ∈ (nodeAccesses d.widths d.context d.input d.node.evs).take n := mem
  rw [all, size, List.take_left] at mem
  exact ⟨y, mem, of_decide_eq_true consumes⟩

/-! ## A read of a guard -/

/-- A guard's test after its first `n` reads. -/
def testAfter (s : Store) : Nat → Test → Option Test
  | 0, t => some t
  | n + 1, .read p k => (s.get? p).bind fun h => testAfter s n (k h)
  | _ + 1, _ => none

/-- Whether strand `s` waits at `m` at the atomic statement of a node, and read
`n` of its guard's test reads a value of the kind `κ`. -/
def guardReadAt (R : Realized C P T) (at_ : Nat × Nat) (s : StrandId) (n : Nat) (κ : Kind T) (m : Machine P) : Bool :=
  m.ended.isNone &&
  match m.strand? s with
  | none => false
  | some st =>
    st.pending.isEmpty &&
    match st.mode, st.frames with
    | .atomic o h seen _, f :: _ =>
      h.words[seen.length]?.isNone && !(m.strands.any fun x => x.id != st.id && x.holding.contains o) &&
      (match nodeAt? R.tc R.prog R.pr at_.1 at_.2 with
      | none => false
      | some (c, a, node) =>
        decide (R.nodeOf f.point = some at_) && plainRefs c.body m.store f.act &&
        match testAfter m.store n (h.test (seen.map (·.1))),
          (guardReads (keyWidths (R.val m f)) c a node)[n]? with
        | some (.read q _), some sa =>
          let x : Access := { kind := .read, place := q }
          accessMatches R.tc (R.val m f) m.store m.store f.act [q] x sa &&
          accessHeld c (R.val m f) m.store m.store (stackRootTy R.prog R.nodeOf st.frames m.store) f.act [] x sa &&
          x.defined m.store [o] && decide (accessKind c (fun _ => none) sa = some κ) &&
          (match m.store.get? q with
            | some v => admitsB R.tc κ v
            | none => false)
        | _, _ => false)
    | _, _ => false

/-- `GuardRead` holds where the test does. -/
theorem guard_read {R : Realized C P T} {m : Machine P} {at_ : Nat × Nat} {s : StrandId} {n : Nat} {κ : Kind T}
    (reached : R.run.Reached m) (transfers : transfersFollowTailCalls R.prog = true)
    (named : programPlacesNamed R.tc R.pr R.prog = true) (ok : guardReadAt R at_ s n κ m = true) :
    ∃ d : RowSite P T, d.entry = m.store ∧ (d.fn, d.j) = at_ ∧ GuardRead d κ := by
  unfold guardReadAt at ok
  obtain ⟨live, ok⟩ := Bool.and_eq_true_iff.mp ok
  have live : m.ended = none := Option.isNone_iff_eq_none.mp live
  cases look : m.strand? s with
  | none => rw [look] at ok; cases ok
  | some st =>
  rw [look] at ok
  dsimp only at ok
  obtain ⟨none_, ok⟩ := Bool.and_eq_true_iff.mp ok
  have none_ : st.pending = [] := List.isEmpty_iff.mp none_
  cases mode : st.mode with
  | run => rw [mode] at ok; cases ok
  | joining _ _ _ => rw [mode] at ok; cases ok
  | host _ _ _ _ _ => rw [mode] at ok; cases ok
  | atomic o h seen next =>
  cases frames : st.frames with
  | nil => rw [mode, frames] at ok; cases ok
  | cons f fs =>
  rw [mode, frames] at ok
  dsimp only at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨words, others⟩, ok⟩ := ok
  have words : h.words[seen.length]? = none := Option.isNone_iff_eq_none.mp words
  have others : m.strands.any (fun x => x.id != st.id && x.holding.contains o) = false := by
    simpa only [Bool.not_eq_true'] using others
  cases found : nodeAt? R.tc R.prog R.pr at_.1 at_.2 with
  | none => rw [found] at ok; cases ok
  | some cell =>
  obtain ⟨c, input, node⟩ := cell
  rw [found] at ok
  dsimp only at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨point, plain⟩, ok⟩ := ok
  have point : R.nodeOf f.point = some at_ := of_decide_eq_true point
  obtain ⟨fn, j, b, node', a, G, x, p, guard, t, _, point', body, atNode, state, only, agree, shared, saved, decl,
    stateTy, fit⟩ := GuardReads.waiting_at reached live Realized.run_calm look none_ mode words others frames
  change R.nodeOf f.point = some (fn, j) at point'
  change R.prog[fn]? = some b at body
  change R.stateAt fn j = some a at state
  rw [point] at point'
  obtain rfl := Option.some.inj point'
  have there : nodeAt? R.tc R.prog R.pr fn j = some (ctxAt R.tc (R.pr fn) b j, a, node') := by
    simp [nodeAt?, body, Realized.ins_of_stateAt body state, atNode, ctxAt]
  have same := there.symm.trans found
  simp only [Option.some.injEq, Prod.mk.injEq] at same
  obtain ⟨rfl, rfl, rfl⟩ := same
  split at ok
  case h_2 => cases ok
  rename_i q k sa _ index
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨matched, held⟩, defined⟩, kind⟩, ok⟩ := ok
  cases got : m.store.get? q with
  | none => rw [got] at ok; cases ok
  | some v =>
  rw [got] at ok
  let d : RowSite P T :=
    { tc := R.tc, pr := R.pr, prog := R.prog, nodeOf := R.nodeOf, frames := st.frames, f, fn, j, b, node := node',
      input := a, val := R.val m f, entry := m.store, history := m.trace, runs := fun _ => none }
  rw [← frames] at held
  exact ⟨d, rfl, rfl,
    { bodies := judged reached transfers named
      top := ⟨fs, frames⟩
      point := point
      body := body
      atNode := there
      constants := reached.2.2.1.constantsHeld reached.2.2.2.1
      agrees := agree
      shared := ⟨G, shared⟩ },
    x, p, guard, t, o, sa, q, v, only, saved, decl, stateTy, fit, plainRefs_kinded plain, List.mem_of_getElem? index,
    ⟨rfl, matched, held⟩, defined, got, of_decide_eq_true kind, admitsB_sound ok⟩

end

end Probe.EventReads
