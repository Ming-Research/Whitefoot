module

public import Whitefoot.ViewsAgree
public import Whitefoot.OwnProofs.MemberControls
public import Whitefoot.ConcurrencyProof.StrandOrigins
public import Whitefoot.Unrecorded

/-!
# Origins at self-tail calls

The projected frame of a member has the member's origin but the starter's
activation. A self-tail call must keep the origin of the activation it
replaces. The control check excludes such a call in a member, and an empty
return has no row in the projection.
-/

@[expose] public section


namespace Kernel.InOrder

variable {C P Ty : Type} [Code C P] [PointReading P]

/-- Only the control facts needed by the member simulation. The
ownership checks on accesses and values belong to the full row relation. -/
structure SuppliedTurn (R : Realized C P Ty) (m : Machine P) (st : Strand P) (f : Frame P) : Prop where
  absent : R.nodeOf f.point = none
  marked : ∃ a, R.nodeOf.supplied f.point = some a
  own : f.readAct = f.act
  ends : ∀ {store events ctl}, R.result m st f = .ok store events ctl →
    (ownedByNoKind ctl ∨ ∃ values, ctl = .ret values) ∧
    ∀ ms cells next, ctl ≠ .overlap ms cells next

/-- Obtain the simulation facts from the two views of this same point.
Confinement excludes a nonempty group. The linked row must also
exclude the empty group, which has no member entry to inspect. -/
theorem SuppliedTurn.of_confined {R : Realized C P Ty} {m : Machine P} {st : Strand P} {f : Frame P}
    {T K : Type} {prog : Prog T K} {layout : Realization T P} {vm : ViewMap}
    {a : SuppliedPoint Ty} {decl : Fn T K}
    (agree : RunsAgree vm R.nodeOf layout R.val)
    (marked : R.nodeOf.supplied f.point = some a)
    (confined : SuppliedCodeConfined R.code prog layout)
    (found : prog.fn? (vm.name a.fn) = some decl) (body : decl.body = none) (host : decl.host = false)
    (own : f.readAct = f.act)
    (noEmpty : ∀ store events cells next, R.result m st f ≠ .ok store events (.overlap [] cells next)) :
    SuppliedTurn R m st f := by
  obtain ⟨absent, point, _⟩ := agree.supplied _ _ marked
  refine ⟨absent, ⟨a, marked⟩, own, ?_⟩
  intro store events ctl ran
  have ends := ((confined.2 _ decl found body host).2 f.point f.act point).exec
    (show execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] = .ok store events ctl from ran)
  rcases ends with ⟨kind, members, _⟩ | ⟨values, rfl, _⟩
  · refine ⟨.inl kind, ?_⟩
    rintro ms cells next rfl
    cases ms with
    | nil => exact noEmpty store events cells next ran
    | cons => cases members
  · exact ⟨.inr ⟨values, rfl⟩, fun _ _ _ eq => by cases eq⟩

/-- A source statement, a silent member return or a private library row, whose
row changes no window record. -/
def RowsAt [DecidableEq Ty] (R : Realized C P Ty) (m : Machine P) : Prop :=
  ∀ s st f rest, RunningFrame R.code R.env m s st f → st.frames = f :: rest →
    RowUnapplied R.code m st f rest ∧ ((∃ fn j c a node, R.nodeOf f.point = some (fn, j) ∧
      nodeAt? R.tc R.prog R.pr fn j = some (c, a, node) ∧
      checkedRow c fn R.prog R.nodeOf (R.val m f) a node m.store (rowStoreBefore R.code m st f)
        f rest (m.counts f.origin).started (R.result m st f) = true) ∨
    (∃ below tail, rest = below :: tail ∧
      MemberControl.ends R.nodeOf f below (Code.rowAt R.code f.point f.act) = true) ∨
    SuppliedTurn R m st f)

omit [PointReading P] in
private theorem tail_source {pt : P} {k : Option (ActId × List (Frame P))} {res : RowResult P}
    {u es entry args rel}
    (ran : result (control pt k) res = .ok u es (.tail entry args rel)) :
    ∃ p, res = .ok u es (.tail p args rel) := by
  cases res with
  | stuck => cases ran
  | ok store events ctl =>
    cases ctl with
    | tail p => cases ran; exact ⟨p, rfl⟩
    | overlap ms =>
      cases ms with
      | nil => cases ran
      | cons x xs => cases x; cases ran
    | _ => cases ran

variable [DecidableEq Ty] {R : Realized C P Ty} {m : Machine P}

/-- At a tail call the original frame reads its own activation. -/
theorem RowsAt.tail {s st f rest u es p args rel} (rows : RowsAt R m)
    (running : RunningFrame R.code R.env m s st f) (frames : st.frames = f :: rest)
    (ran : R.result m st f = .ok u es (.tail p args rel)) : f.readAct = f.act := by
  rcases (rows s st f rest running frames).2 with ⟨_, _, _, _, _, _, _, ok⟩ | ⟨below, _, _, ends⟩ | lib
  · rw [ran] at ok
    obtain ⟨_, read, _⟩ := checked_control ok
    apply Classical.byContradiction
    intro different
    simp [MemberControl.read, beq_eq_false_iff_ne.mpr different] at read
  · have finish := (MemberControl.handover ends).1
    unfold Realized.result at ran
    rw [finish] at ran
    cases ran
  · exact lib.own

/-- Reading the execution at the boundaries suffices for the tail-call
condition. Intermediate machines have no scheduled row. -/
theorem tailOrigins (clock : Numbering) (ord : ActOrder)
    (goes : Machine (Point P) → StepSource → Machine (Point P) → Prop)
    (boundary : ∀ v, (run R clock ord goes).Passes (Machine.start (Program.mk R.code)) v →
      (run R clock ord goes).Calm v →
      ∃ u, v = project clock R.nodeOf u ∧ Reaches R.code R.env (Machine.start R.code) u ∧ RowsAt R u) :
    (run R clock ord goes).TailOrigins := by
  intro v path calm live s t found pending modeRun g gs top _ u es entry args rel ran
  obtain ⟨m, rfl, reach, rows⟩ := boundary v path calm
  unfold project at found
  rw [lookup] at found
  cases lookupSt : m.strand? s with
  | none => rw [lookupSt] at found; cases found
  | some st =>
    rw [lookupSt] at found
    obtain rfl := Option.some.inj found
    have ready : st.mode = .run := by
      change mode Point.own st.mode = .run at modeRun
      cases eq : st.mode <;> rw [eq] at modeRun <;> first | rfl | cases modeRun
    change stack R.nodeOf st.frames = g :: gs at top
    cases frames : st.frames with
    | nil => rw [frames] at top; cases top
    | cons f rest =>
      have home := StrandOrigins.homes reach s st lookupSt f (by rw [frames]; exact List.mem_cons_self)
      rw [frames] at top
      change push R.nodeOf f (stack R.nodeOf rest) = g :: gs at top
      cases tail : stack R.nodeOf rest with
      | nil => rw [tail] at top; cases top; exact home.symm
      | cons h hs =>
        rw [tail, push] at top
        split at top
        · rename_i merge
          cases top
          unfold represent at ran
          split at ran
          · cases ran
          · change execRow st.reach (row (control f.point (some (f.act, expand h)))
              (Code.rowAt R.code f.point f.act)) m.store [] = .ok u es (.tail entry args rel) at ran
            rw [exec] at ran
            obtain ⟨p, source⟩ := tail_source ran
            have ownAct := rows.tail (s := s) (st := st) (f := f)
              ⟨reach, live, lookupSt, pending, ready, rest, frames⟩ frames source
            simp [ownAct] at merge
        · cases top
          exact home.symm

end Kernel.InOrder
