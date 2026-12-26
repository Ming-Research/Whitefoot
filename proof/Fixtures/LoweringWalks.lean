import Fixtures.Lowering

/-!
# The lowering's creations and starts carry their types' walks

`RealizesProgram` takes every creation a step makes to carry, as a function,
the derived walk of the type its node's sharing names
(`CreationsWalkTheirType`), which no step's own clauses can compare. This file
proves that the lowering of `Lowering.lean`, with no row patched, meets it:
the only control of its rows that creates is the one its `share` event's row
finishes with, and that one carries `releaseWalk cells t` for the type `t`
the event names. Each start carries the resolved result's walk.
Each row builder finishes only with what its continuations
finish with (`RowFinishes`).
-/

namespace OwnFixture

open Kernel

section
variable {Q : Control Pt → Prop}

theorem fin_withSym {b : Body T} {act : ActId} {i : Sym} {k : Nat → Row Pt}
    (hk : ∀ n, RowFinishes Q (k n)) : RowFinishes Q (withSym b act i k) := by
  unfold withSym
  split <;> first
    | exact .read _ _ fun _ => hk _
    | exact hk _

theorem fin_withWords (q : Place) :
    ∀ (ws : List Nat) (k : List Nat → Row Pt), (∀ vs, RowFinishes Q (k vs)) →
      RowFinishes Q (withWords q ws k)
  | [], _, hk => hk []
  | _ :: rest, _, hk => .read _ _ fun _ => fin_withWords q rest _ fun _ => hk _

theorem fin_withShape {t : T} {q : Place} {k : Nat → Nat → Row Pt}
    (hk : ∀ h c, RowFinishes Q (k h c)) : RowFinishes Q (withShape t q k) := by
  unfold withShape
  split <;> first
    | exact fin_withWords q _ _ fun _ => hk _ _
    | exact hk _ _

theorem fin_readKeyBytes :
    ∀ (ps : List Place) (k : Prelude.MapKey → Row Pt), (∀ key, RowFinishes Q (k key)) →
      RowFinishes Q (Row.readKeyBytes ps k)
  | [], _, hk => hk []
  | _ :: ps, _, hk => .read _ _ fun h => by
    cases h with
    | owned v =>
      dsimp only
      split
      · exact fin_readKeyBytes ps _ fun _ => hk _
      · exact .outside _
    | _ => exact .outside _

theorem fin_mapEntry {m bytes : Held} {k : Held → Row Pt} (hk : ∀ h, RowFinishes Q (k h)) :
    RowFinishes Q (Row.mapEntry m bytes k) := by
  unfold Row.mapEntry
  split
  · exact fin_readKeyBytes _ _ fun _ => hk _
  · exact .outside _

theorem fin_mapEntries {m keys : Held} {k : Held → Row Pt} (hk : ∀ h, RowFinishes Q (k h)) :
    RowFinishes Q (Row.mapEntries m keys k) := by
  unfold Row.mapEntries
  split
  · refine .read _ _ fun h => ?_
    cases h with
    | owned v =>
      dsimp only
      split
      · exact hk _
      · exact .outside _
    | _ => exact .outside _
  · exact .outside _

theorem fin_stepRow {b : Body T} {act : ActId} {sel : Sel} {s : StepR T} {k : Sel → Row Pt}
    (hk : ∀ sel, RowFinishes Q (k sel)) : RowFinishes Q (stepRow b act sel s k) := by
  unfold stepRow
  split <;> first
    | exact hk _
    | exact .outside _
    | exact fin_withSym fun _ => hk _
    | exact fin_withSym fun _ => fin_withShape fun _ _ => hk _
    | exact fin_withSym fun _ => fin_withSym fun _ => fin_withShape fun _ _ => hk _
    | exact fin_withSym fun _ => fin_withSym fun _ => hk _
    | exact fin_withSym fun _ => fin_withWords _ _ _ fun _ => fin_withShape fun _ _ => hk _
    | exact fin_withSym fun _ => by split <;> first | exact hk _ | exact .outside _
    | (split
       · exact .outside _
       · exact fin_withSym fun _ => fin_withSym fun _ => hk _)
    | (split
       · exact hk _
       · exact .outside _)
    | (split
       · exact .read _ _ fun _ => fin_mapEntry fun _ => by split <;> first | exact hk _ | exact .outside _
       · exact .outside _)

theorem fin_stepsRow {b : Body T} {act : ActId} :
    ∀ (sel : Sel) (ss : List (StepR T)) (k : Sel → Row Pt), (∀ sel, RowFinishes Q (k sel)) →
      RowFinishes Q (stepsRow b act sel ss k)
  | sel, [], _, hk => hk sel
  | _, _ :: rest, _, hk => fin_stepRow fun sel' => fin_stepsRow sel' rest _ hk

theorem fin_captureRow {b : Body T} {act : ActId} {p : RPlace T} {k : List Place → Sel → Row Pt}
    (hk : ∀ ks sel, RowFinishes Q (k ks sel)) : RowFinishes Q (captureRow b act p k) := by
  unfold captureRow
  split <;> first
    | exact fin_stepsRow _ _ _ (hk _)
    | exact .outside _
    | exact .read _ _ fun _ => by split <;> first | exact fin_stepsRow _ _ _ (hk _) | exact .outside _
    | (split <;> first
        | exact fin_stepsRow _ _ _ (hk _)
        | exact .read _ _ fun _ => by split <;> first | exact fin_stepsRow _ _ _ (hk _) | exact .outside _)

theorem fin_resolveRow {b : Body T} {act : ActId} {p : RPlace T} {k : Sel → Row Pt}
    (hk : ∀ sel, RowFinishes Q (k sel)) : RowFinishes Q (resolveRow b act p k) :=
  fin_captureRow (k := fun _ => k) (fun _ => hk)

theorem fin_onePlace {sel : Sel} {k : Place → Row Pt} (hk : ∀ q, RowFinishes Q (k q)) :
    RowFinishes Q (onePlace sel k) := by
  cases sel with
  | one q => exact hk q
  | elems _ _ => exact .outside _

theorem fin_readRow {b : Body T} {act : ActId} {p : RPlace T} {k : Held → Row Pt}
    (hk : ∀ h, RowFinishes Q (k h)) : RowFinishes Q (readRow b act p k) := by
  unfold readRow
  split
  · exact .read _ _ fun h => by
      cases h with
      | range base es ks => exact hk _
      | _ => exact .outside _
  · exact fin_resolveRow fun _ => fin_onePlace fun _ => .read _ _ hk

theorem fin_leafRow {b : Body T} {act : ActId} (l : Leaf T) {k : Held → Row Pt}
    (hk : ∀ h, RowFinishes Q (k h)) : RowFinishes Q (leafRow b act l k) := by
  cases l with
  | lit v => exact hk _
  | use p sp =>
    cases sp with
    | bare => exact fin_readRow hk
    | move => exact fin_resolveRow fun _ => fin_onePlace fun _ => .consume _ _ hk

theorem fin_leavesRow {b : Body T} {act : ActId} :
    ∀ (ls : List (Leaf T)) (k : List Held → Row Pt), (∀ hs, RowFinishes Q (k hs)) →
      RowFinishes Q (leavesRow b act ls k)
  | [], _, hk => hk []
  | l :: ls, _, hk => fin_leafRow l fun _ => fin_leavesRow ls _ fun _ => hk _

theorem fin_argsRow {b : Body T} {act : ActId} :
    ∀ (args : List (Arg T)) (k : List Held → Row Pt), (∀ hs, RowFinishes Q (k hs)) →
      RowFinishes Q (argsRow b act args k)
  | [], _, hk => hk []
  | .own l :: args, _, hk => fin_leafRow l fun _ => fin_argsRow args _ fun _ => hk _
  | .ref _ :: args, _, hk => fin_captureRow fun _ _ => fin_argsRow args _ fun _ => hk _

theorem fin_writesRow {act : ActId} :
    ∀ (ws : List (String × Held)) (next : Row Pt), RowFinishes Q next → RowFinishes Q (writesRow act ws next)
  | [], _, h => h
  | _ :: rest, _, h => .write _ _ _ (fin_writesRow rest _ h)

/-- An event that is not its node's last finishes only as the row after it
does. -/
theorem fin_evRow {c : Ctx T} {b : Body T} {act : ActId} {st : AState T} {k : Nat} {e : Ev T} {next : Row Pt}
    (h : RowFinishes Q next) : RowFinishes Q (evRow c b act st k e next) := by
  unfold evRow
  split <;> first
    | exact .outside _
    | exact fin_leavesRow _ _ fun _ => .write _ _ _ h
    | exact fin_leavesRow _ _ fun _ => fin_resolveRow fun _ => fin_onePlace fun _ => by
        split <;> first
          | exact .read _ _ fun _ => .write _ _ _ (.write _ _ _ h)
          | exact .write _ _ _ h
    | exact fin_readRow fun _ => h
    | exact fin_resolveRow fun _ => fin_onePlace fun _ => .read _ _ fun _ => h
    | exact fin_captureRow fun _ _ => .write _ _ _ h
    | exact fin_captureRow fun _ _ => fin_onePlace fun _ => fin_captureRow fun _ _ => fin_onePlace fun _ =>
        fin_mapEntries fun _ => .write _ _ _ h
    | (split <;> first
        | exact fin_resolveRow fun _ => fin_onePlace fun _ =>
            fin_resolveRow fun _ => fin_onePlace fun _ =>
              .read _ _ fun _ => .read _ _ fun _ => .write _ _ _ (.write _ _ _ h)
        | exact fin_captureRow fun _ _ => .write _ _ _ h
        | exact .outside _)
    | exact fin_leafRow _ fun _ => fin_writesRow _ _ h
    | exact fin_argsRow _ _ fun _ => fin_writesRow _ _ h
    | (split <;> first
        | exact fin_resolveRow fun _ => fin_onePlace fun _ => fin_withWords _ _ _ fun _ =>
            .consume _ _ fun _ => .write _ _ _ (.write _ _ _ h)
        | exact .outside _)

end

/-- A control that creates an object carries the derived walk of the type the
event `e` shares, which is a `share` event. -/
def CreatesFrom (e : Ev T) (c : Control Pt) : Prop :=
  ∀ k w v d n, c = .create k w v d n → ∃ x s t, e = .share x s t ∧ w = releaseWalk cells t

/-- A control that creates an object carries the derived walk of the type the
last of the events `evs` shares, which is a `share` event. -/
def CreatesLast (evs : List (Ev T)) (c : Control Pt) : Prop :=
  ∀ k w v d n, c = .create k w v d n → ∃ x s t, evs.getLast? = some (.share x s t) ∧ w = releaseWalk cells t

/-- A control that creates an object at node `j` of function `fn` carries the
derived walk of the type the node's last event shares. -/
def WalkAt (L : Lowered) (fn j : Nat) (c : Control Pt) : Prop :=
  (∀ k w v d n, c = .create k w v d n →
    ∃ (b : Body T) (node : Node T) (x : String) (s : Src T) (t : T),
      L.prog[fn]? = some b ∧ b.nodes[j]? = some node ∧ node.evs.getLast? = some (.share x s t) ∧
        w = releaseWalk cells t) ∧ StartWalkAgrees cells L.prog (fun p : Pt => some p) c

/-- A call's control creates nothing and starts nothing. -/
theorem callControl_plain (L : Lowered) (f : Nat) (hs : List Held) (dest : List Place) (next : Pt) (e : Ev T) :
    CreatesFrom e (callControl L f hs dest next) ∧
      StartWalkAgrees cells L.prog (fun p : Pt => some p) (callControl L f hs dest next) := by
  unfold callControl
  split
  · exact ⟨(by intro _ _ _ _ _ h; cases h), True.intro⟩
  · dsimp only
    split <;> exact ⟨(by intro _ _ _ _ _ h; cases h), True.intro⟩

/-- The row of a node's last event creates only at a `share` event, with the
derived walk of the type it names. -/
theorem fin_lastRow (L : Lowered) (c : Ctx T) (b : Body T) (fn : Nat) (act : ActId) (node : Node T)
    (st : AState T) (rel : List (Place × (Owned → List ObjId))) (ends : List String) (k : Nat) (e : Ev T) :
    RowFinishes (fun ctl => CreatesFrom e ctl ∧ StartWalkAgrees cells L.prog (fun p : Pt => some p) ctl)
      (lastRow L c b fn act node st rel ends k e) := by
  unfold lastRow
  dsimp only
  split <;> first
    | exact .finish _ ⟨(by intro _ _ _ _ _ h; cases h), True.intro⟩
    | exact fin_argsRow _ _ fun _ => .finish _ (callControl_plain _ _ _ _ _ _)
    | exact fin_resolveRow fun _ => fin_onePlace fun _ => by
        try dsimp only
        split <;> first
          | exact .consume _ _ fun _ => fin_argsRow _ _ fun _ => .finish _ (callControl_plain _ _ _ _ _ _)
          | exact .read _ _ fun _ => fin_argsRow _ _ fun _ => .finish _ (callControl_plain _ _ _ _ _ _)
    | exact fin_leavesRow _ _ fun _ => by
        split <;> first
          | exact .finish _ ⟨(by intro _ _ _ _ _ h; cases h), True.intro⟩
          | exact .outside _
    | exact fin_leavesRow _ _ fun _ =>
        .finish _ ⟨(by intro _ _ _ _ _ h; cases h; exact ⟨_, _, _, rfl, rfl⟩), True.intro⟩
    | (rename_i f args dest
       exact fin_leavesRow _ _ fun _ =>
         .finish _ ⟨(by intro _ _ _ _ _ h; cases h), by intro g hg; cases hg; cases dest <;> rfl⟩)
    | exact fin_leavesRow _ _ fun _ => .finish _ ⟨(by intro _ _ _ _ _ h; cases h), True.intro⟩
    | exact .write _ _ _ (.finish _ ⟨(by intro _ _ _ _ _ h; cases h), True.intro⟩)
    | exact fin_resolveRow fun _ => fin_onePlace fun _ =>
        .read _ _ fun _ => .finish _ ⟨(by intro _ _ _ _ _ h; cases h), True.intro⟩
    | exact fin_evRow (.finish _ ⟨(by intro _ _ _ _ _ h; cases h), True.intro⟩)
    | (rename_i f n
       generalize List.range n = l
       induction l with
       | nil => exact .finish _ ⟨(by intro _ _ _ _ _ h; cases h), True.intro⟩
       | cons _ _ ih => exact .consume _ _ fun _ => fin_writesRow _ _ ih)
    | exact fin_resolveRow fun _ => fin_onePlace fun _ => .read _ _ fun _ => by
        split <;> first
          | exact .finish _ ⟨(by intro _ _ _ _ _ h; cases h), True.intro⟩
          | exact .outside _
          | (split <;> first
              | exact .write _ _ _ (.finish _ ⟨(by intro _ _ _ _ _ h; cases h), True.intro⟩)
              | exact .outside _)

/-- The row of a read or a claim of a cell's word only returns. -/
theorem fin_decisionRow (act : ActId) (h : RPlace T) (s : Src T) :
    RowFinishes (fun ctl => ∃ vs, ctl = .ret vs) (decisionRow act h s) := by
  have returns : ∀ (cell : Held) (wish : Option Owned),
      RowFinishes (fun ctl => ∃ vs, ctl = .ret vs) (Prelude.decision (P := Pt) cell wish) := by
    intro cell wish
    have done : ∀ x : Held, RowFinishes (fun ctl => ∃ vs, ctl = .ret vs)
        (match x with
          | .owned v => Prelude.ret (P := Pt) v
          | _ => .outside "invalid decision word") := by
      intro x
      cases x with
      | owned v => exact .finish _ ⟨_, rfl⟩
      | ref _ _ => exact .outside _
      | range _ _ _ => exact .outside _
    unfold Prelude.decision
    split
    · refine .read _ _ fun x => ?_
      split
      · dsimp only
        split
        · exact .read _ _ fun x => done x
        · exact .claim _ _ _ fun x => done _
      · exact .outside _
    · exact .outside _
  unfold decisionRow
  split
  · exact .read _ _ fun _ => returns _ _
  · exact .read _ _ fun _ => returns _ _
  · exact .outside _

/-- Two or more events are run as the read or claim of a cell's word that a
return follows, or as their first event and then the rest. -/
theorem evsRow_two (L : Lowered) (c : Ctx T) (b : Body T) (fn : Nat) (act : ActId) (node : Node T)
    (rel : List (Place × (Owned → List ObjId))) (ends : List String) (k : Nat) (st : AState T) (e e' : Ev T)
    (es : List (Ev T)) :
    (∃ h s, evsRow L c b fn act node rel ends k st (e :: e' :: es) = decisionRow act h s) ∨
      evsRow L c b fn act node rel ends k st (e :: e' :: es) =
        evRow c b act st k e (evsRow L c b fn act node rel ends (k + 1) (evStep c st e).1 (e' :: es)) := by
  cases e with
  | decide h claim =>
    cases es with
    | nil =>
      cases e' with
      | ret s _ =>
        cases s with
        | none => exact .inr (evsRow.eq_def ..)
        | some s => exact .inl ⟨h, s, evsRow.eq_def ..⟩
      | _ => exact .inr (evsRow.eq_def ..)
    | cons _ _ =>
      cases e' with
      | ret s _ => cases s <;> exact .inr (evsRow.eq_def ..)
      | _ => exact .inr (evsRow.eq_def ..)
  | _ => exact .inr (evsRow.eq_def ..)

/-- A node's events create only at their last, a `share` event, with the
derived walk of the type it names. -/
theorem fin_evsRow (L : Lowered) (c : Ctx T) (b : Body T) (fn : Nat) (act : ActId) (node : Node T)
    (rel : List (Place × (Owned → List ObjId))) (ends : List String) :
    ∀ (k : Nat) (st : AState T) (evs : List (Ev T)),
      RowFinishes (fun ctl => CreatesLast evs ctl ∧ StartWalkAgrees cells L.prog (fun p : Pt => some p) ctl)
        (evsRow L c b fn act node rel ends k st evs)
  | _, _, [] => .finish _ ⟨(by intro _ _ _ _ _ h; cases h), True.intro⟩
  | i, st, [e] => (fin_lastRow L c b fn act node st rel ends i e).mono fun _ hc =>
      ⟨fun k w v d n h =>
        let ⟨x, s, t, he, hw⟩ := hc.1 k w v d n h
        ⟨x, s, t, by simp [he], hw⟩, hc.2⟩
  | i, st, e :: e' :: es => by
    rcases evsRow_two L c b fn act node rel ends i st e e' es with ⟨h, s, eq⟩ | eq <;> rw [eq]
    · refine (fin_decisionRow act h s).mono fun _ hc => ?_
      obtain ⟨_, rfl⟩ := hc
      exact ⟨fun _ _ _ _ _ h => (by cases h), True.intro⟩
    · exact fin_evRow ((fin_evsRow L c b fn act node rel ends (i + 1) (evStep c st e).1 (e' :: es)).mono
      fun _ hc => ⟨fun k w v d n h =>
        let ⟨x, s, t, he, hw⟩ := hc.1 k w v d n h
        ⟨x, s, t, by first | exact he | simpa using he, hw⟩, hc.2⟩)

/-- What a creation or start at a node's row carries, from its events' last. -/
theorem walkAt_of_last (L : Lowered) (fn j : Nat) {b : Body T} {node : Node T}
    (hb : L.prog[fn]? = some b) (hn : b.nodes[j]? = some node) :
    ∀ ctl, CreatesLast node.evs ctl ∧ StartWalkAgrees cells L.prog (fun p : Pt => some p) ctl →
      WalkAt L fn j ctl :=
  fun _ hc => ⟨fun k w v d n h =>
    let ⟨x, s, t, he, hw⟩ := hc.1 k w v d n h
    ⟨b, node, x, s, t, hb, hn, he, hw⟩, hc.2⟩

/-- The row of node `j` of function `fn` creates only where the node's last
event shares, with the derived walk of the type it names. -/
theorem fin_nodeRow (L : Lowered) (fn j : Nat) (act : ActId) :
    RowFinishes (WalkAt L fn j) (nodeRow L fn j act) := by
  unfold nodeRow
  split
  · exact .outside _
  · split
    · dsimp only
      first
        | exact (fin_evsRow L _ _ fn act _ _ _ _ _ _).mono (walkAt_of_last L fn j ‹_› ‹_›)
        | (split
           exact (fin_evsRow L _ _ fn act _ _ _ _ _ _).mono (walkAt_of_last L fn j ‹_› ‹_›))
    · exact .outside _

/-- The creation and start walks the lowering gives at a single row. -/
theorem lowering_walkAt (L : Lowered) (hL : L.patch = []) (pt : Pt) (act : ActId) :
    RowFinishes (WalkAt L pt.1 pt.2) (Code.rowAt L pt act) := by
  change RowFinishes (WalkAt L pt.1 pt.2) (L.rowAt pt act)
  simpa [Lowered.rowAt, hL] using fin_nodeRow L pt.1 pt.2 act

/-- The lowering, with no row patched, carries at every creation the derived
walk of the type its node's sharing names. -/
theorem lowering_creationsWalkTheirType (L : Lowered) (hL : L.patch = []) (env : Env) :
    CreationsWalkTheirType L env cells L.prog (fun p => some p) := by
  intro m s st f store evs k w v d n _ hx
  obtain ⟨b, node, x, src, t, hb, hn, he, hw⟩ :=
    (own_execRow_finishes st.reach (lowering_walkAt L hL f.point f.act) hx).1 k w v d n rfl
  exact ⟨f.point.1, f.point.2, b, node, x, src, t, rfl, hb, hn, he, hw⟩

end OwnFixture
