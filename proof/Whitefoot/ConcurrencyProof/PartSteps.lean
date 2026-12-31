module

public import Whitefoot.ConcurrencyProof.PartComparison
public import Whitefoot.ConcurrencyProof.HeldEnds
public import Whitefoot.ConcurrencyProof.JoinCopies

/-! # From a common row to a common strand step

Control sees one machine with several stores. On return, order and release
are checked for the entire activation, even for cells below a root.
-/

@[expose] public section

namespace Kernel.Varied

variable {C P I : Type} {W : Place → Prop} {b : I} {s t : I → Store}

theorem PartStores.bind (h : PartStores W b s) (act : ActId) (args : List (String × Held))
    (fresh : ∀ i n, (s i).root? (.binding act n) = none) :
    PartStores W b (fun i => bindArgs (s i) act args) :=
  fun i p hp => (MemberEdits.Edited.bind args (fresh b) (fresh i)).entry p (h i p hp)

/-- Retire the whole temporary mask of a returning activation. -/
theorem PartStores.drop (h : PartStores W b s) (act : ActId) :
    PartStores (fun p => W p ∧ ∀ n, p.root ≠ .binding act n) b
      (fun i => (s i).dropActivation act) := by
  intro i p hp
  rcases MemberEdits.bindingOf p.root act with ⟨n, e⟩ | away
  · have same : ((s b).dropActivation act).root? p.root = ((s i).dropActivation act).root? p.root := by
      rw [e, FrameStep.root?_drop_self, FrameStep.root?_drop_self]
    refine ⟨ReplayEdits.agrees_of_root same ?_, MemberEdits.entry_of_root same⟩
    rw [e, ReplayEdits.rootExists_dropped, ReplayEdits.rootExists_dropped]
  · apply (MemberEdits.Edited.drop (s b) (s i) act).entry
    apply h i
    intro q hq
    by_cases eq : p.root = q.root
    · exact hp q ⟨hq, eq ▸ away⟩
    · simp [Place.overlaps, Place.covers, eq, Ne.symm eq]

theorem drop_same {p : Place} (act : ActId) (a : Store) (away : ∀ n, p.root ≠ .binding act n) :
    (a.dropActivation act).get? p = a.get? p :=
  ReplayEdits.get?_of_root (FrameStep.root?_drop_other a act away)

/-- The location of a temporary's source is recovered from its original
part even when its address in this run is a redirected payload. -/
def Saved (D : PartsAt) (x : CellPart) (k : Keeps) (p : Place) (s : I → Store) : Prop :=
  D.listed x ∧ ∃ e op, x.family = .op e op ∧
    Keeps.Holds op (D.values x) k (fun i => (s i).get? (D.addr x)) (fun i => (s i).get? p)

theorem Saved.kept {D : PartsAt} {x : CellPart} {k : Keeps} {p : Place}
    (prev : Saved D x k p s)
    (cell : ∀ i, (t i).get? (D.addr x) = (s i).get? (D.addr x))
    (temp : ∀ i, (t i).get? p = (s i).get? p) : Saved D x k p t := by
  unfold Saved
  simp only [cell, temp]
  exact prev

theorem Saved.write {D : PartsAt} {x : CellPart} {p : Place} {e : Owned}
    {op : Owned → Owned → Owned} (h : Saved D x .result p s)
    (family : x.family = .op e op) (write : ∀ i, (t i).get? (D.addr x) = (s i).get? p) :
    Change (D.values x) x.family (fun i => (s i).get? (D.addr x)) (fun i => (t i).get? (D.addr x)) := by
  obtain ⟨_, e', op', eq, kept⟩ := h
  cases family.symm.trans eq
  obtain ⟨d, typed, each⟩ := kept
  rw [family]
  refine .add d typed fun i => ?_
  obtain ⟨u, _, old, value⟩ := each i
  exact ⟨u, old, (write i).trans value⟩

namespace PartSteps

private theorem claims (m : Machine P) (a : Store) (xs : List Access) :
    ({m with store := a} : Machine P).noteClaims xs = {m.noteClaims xs with store := a} := by
  unfold Machine.noteClaims
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    cases x.claim with
    | false => exact ih m
    | true =>
      cases x.place.root with
      | word w =>
        simp only [Machine.obj?]
        cases (m.objects.find? (·.1 == w)).map Prod.snd with
        | none => exact ih m
        | some ob => exact ih (m.setObj w {ob with claims := ob.claims + 1})
      | _ => exact ih m

variable {m : Machine P} {st : Strand P} {f : Frame P} {fs : List (Frame P)}
  {xs : List Access} {es : List Effect} {env : Env} {ctl : Control P}

/-- A control that leaves the same machine outside the store. -/
def Transfer (env : Env) (m : Machine P) (st : Strand P) (f : Frame P) (fs : List (Frame P))
    (ctl : Control P) (xs : List Access) (es : List Effect) (s t : I → Store) : Prop :=
  ∃ n : Machine P, ∀ i, applyControl env {m with store := s i} st f fs ctl xs es =
    .next {n with store := t i} es

theorem go (next : P) : Transfer env m st f fs (.goto next) xs es s s :=
  ⟨m.setStrand {st with frames := {f with point := next} :: fs}, fun _ => rfl⟩

theorem returning {g : Frame P} (base : I) (clear : f.children = []) (dests : f.dests = [])
    (flat : ∀ i, ((s i).held f.act (st.redirect.map (·.2))).any Held.releaseWork = false)
    (order : ∀ i, (s i).activationRoots f.act = (s base).activationRoots f.act) :
    Transfer env m st f (g :: fs) (.ret []) xs es s (fun i => (s i).dropActivation f.act) := by
  let ends := activationEnd ({m with store := s base} : Machine P) f.act
  refine ⟨((m.emit st.id ends).dropActivation f.act).setStrand {st with frames := g :: fs}, fun i => ?_⟩
  have same : activationEnd ({m with store := s i} : Machine P) f.act = ends := by
    simp only [ends, activationEnd, order i]
  simp only [applyControl, clear, dests, List.isEmpty, Bool.not_true, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte, flat i, same, Vary.emit_on]
  rfl

/-- Common events fix the effects and claims before control is transferred.
In particular a change of a sibling under the same root is allowed. -/
theorem row [Code C P] [RecordFree C P] {c : C} {y : StrandId} {events : List RowEvent} (bare : m.unrecorded = m)
    (running : m.ended = none) (found : m.strand? y = some st) (active : st.completed = false)
    (room : m.exhausted env = false) (pending : st.pending = []) (mode : st.mode = .run)
    (stack : st.frames = f :: fs)
    (runs : ∀ i, execRow st.reach (Code.rowAt c f.point f.act) (s i) [] = .ok (t i) events ctl)
    {out : I → Store}
    (transfer : ∀ n : Machine P, Transfer env n {st with steps := st.steps + 1} f fs ctl
      (RowEvent.accesses events) (((RowEvent.accesses events).filter Access.shared).map fun _ => .shared) t out) :
    ∃ n : Machine P, ∀ i, stepStrand c env {m with store := s i} y =
      .next {n with store := out i} (((RowEvent.accesses events).filter Access.shared).map fun _ => .shared) := by
  obtain ⟨n, all⟩ := transfer ((m.emit st.id (events.map RowEvent.toEvKind)).noteClaims (RowEvent.accesses events))
  refine ⟨n, fun i => ?_⟩
  have atY : ({m with store := s i} : Machine P).strand? y = some st := found
  have ex : ({m with store := s i} : Machine P).exhausted env = false := room
  have runRow (z : Machine P) (on_ : z.ended = none) (at_ : z.strand? y = some st)
      (space : z.exhausted env = false) :
      stepStrand c env z y = rowStep c env z {st with steps := st.steps + 1} := by
    simp only [stepStrand, on_, at_, active, space, Bool.false_eq_true, ↓reduceIte, pending, mode]
  rw [runRow {m with store := s i} running atY ex, rowStep_ok (m := {m with store := s i}) (c := c)
    (st := {st with steps := st.steps + 1}) (Machine.bare_members (m := m) bare)
    (Machine.bare_strand (st := st) bare found) (f := f) (fs := fs) (s₁ := t i) (evs := events) (ctl := ctl) stack (runs i)]
  change applyControl env ((({m with store := t i} : Machine P).emit st.id
    (events.map RowEvent.toEvKind)).noteClaims (RowEvent.accesses events)) _ _ _ _ _ _ = _
  rw [Vary.emit_on, claims]
  exact all i

end PartSteps

/-- The copies of distinct parts are separate even if both use the same
sparse root. This quantifies over all possible keys, not a sample. -/
theorem copies_separate {cells : List Cell} {x z : CellPart} (y : StrandId)
    (hx : x.In cells) (hz : z.In cells) (ne : x ≠ z) :
    (x.copy (y, 0)).overlaps (z.copy (y, 0)) = false := by
  cases eq : (x.copy (y, 0)).overlaps (z.copy (y, 0)) with
  | false => rfl
  | true =>
    rcases Bool.or_eq_true_iff.mp eq with a | a
    · exact absurd (Segments.copyPart_same hx hz a (ov_covers_refl _)) ne
    · exact absurd (Segments.copyPart_same hx hz (ov_covers_refl _) a) ne

theorem Progress.copyWrite {cells : List Cell} {y : StrandId} {T : CellPart → Owned → Prop}
    {x : CellPart} {J : Type} {idx : J → I} {start before after : I → Machine P}
    (prev : Progress (copiesAt cells y T) idx b start before)
    (laws : ∀ z : CellPart, z.In cells → z.family.Lawful (T z)) (hx : x.In cells)
    {w : I → Option Held} (put : ∀ i, (before i).store.put (x.copy (y, 0)) (w i) = some (after i).store)
    (update : Change (T x) x.family (fun i => (before i).store.get? (x.copy (y, 0))) w) :
    Progress (copiesAt cells y T) idx b start after := by
  apply prev.next laws
  intro z hz
  by_cases same : x = z
  · subst z
    have eq : (copiesAt cells y T).read x after = w :=
      funext fun i => StateProof.get?_put_self (put i)
    rw [eq]
    exact update
  · have eq : (copiesAt cells y T).read z after = (copiesAt cells y T).read z before :=
      funext fun i => StateProof.get?_put_apart (put i) (copies_separate y hx hz same)
    rw [eq]
    exact .same

end Kernel.Varied
