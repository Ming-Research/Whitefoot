module

public import Whitefoot.CalleeCover
public import Whitefoot.SourceLaunches
public import Whitefoot.RowReasons.Sites
public import Whitefoot.Determinism

/-! # The head that executed a called body's statement -/

@[expose] public section


namespace Kernel

theorem SourcePt.memberRole_iff (p : SourcePt) : p.memberRole = true ↔ p.OfMember := by
  cases role : p.caller with
  | none => simp [memberRole, inside, callAct?, OfMember, role]
  | some k =>
    cases k with
    | launch range refs w => cases w <;> simp [memberRole, inside, callAct?, OfMember, role]
    | _ => simp [memberRole, inside, callAct?, OfMember, role]

namespace CalleeRows

variable {m n : Machine SourcePt} {y s : StrandId} {a : ActId} {f h : Frame SourcePt}
  {c : Started SiteCode} {env : Env} {b : Begun}

theorem called_iff : m.CalledBy y s f ↔
    f ∈ m.memberLine y s ∧ f.act ≠ (y, 0) ∧ ¬ f.point.OfMember := by
  simp [Machine.CalledBy, ← SourcePt.memberRole_iff]

theorem body_reads_self (body : ¬ f.point.OfMember) : f.readAct = f.act := by
  have role := mt (SourcePt.memberRole_iff f.point).mp body
  simp [SourcePt.memberRole] at role
  show f.point.callAct?.getD ((f.point.inside.map (·.base)).getD f.act) = f.act
  simp [role.1, role.2]

theorem supplied_body {prm : RowParams} {src : Source} (texts : ReaderTexts prm src)
    {caller at_ t entry} (lookup : prm.target caller at_ = some t) (kind : t.kind = .supplied entry) :
    ¬ entry.OfMember := by
  simp [SourcePt.OfMember, (texts.supplied _ _ _ _ lookup kind).1]

theorem supplied_not_call {prm : RowParams} {src : Source} (texts : ReaderTexts prm src)
    {caller at_ t entry} (lookup : prm.target caller at_ = some t) (kind : t.kind = .supplied entry)
    (marked : entry.caller = some (.call a)) : False := by
  apply supplied_body texts lookup kind
  simp [SourcePt.OfMember, marked]

theorem beginning_iff : m.beginning? y a s = some b ↔
    ∃ h, rowFrame? m (.strand s) = some h ∧ m.rowOf y s a h = true ∧
      b = {point := h.point, machine := m, strand := s} := by
  cases head : rowFrame? m (.strand s) with
  | none => simp [Machine.beginning?, Machine.ownRow?, head]
  | some h =>
    cases role : m.rowOf y s a h <;>
      simp [Machine.beginning?, Machine.ownRow?, head, role] <;> exact eq_comm

theorem offset (head : rowFrame? b.machine (.strand b.strand) = some h) (r : String) :
    b.offset y a (.value r b.point.pos) = countIn b.machine.store h r := by
  simp [Begun.offset, head]

theorem call_binding (call : h.point.caller = some (.call a)) (r : String) :
    memberBinding h r = Place.binding a r := by
  simp [memberBinding, call]

/-- The row completed, even if its list of accesses is empty. -/
def Ran (c : Started SiteCode) (y : StrandId) (a : ActId) (b : Begun) : Prop :=
  ∃ h st fs store evs ctl,
    rowFrame? b.machine (.strand b.strand) = some h ∧
    b.machine.rowOf y b.strand a h = true ∧ b.point = h.point ∧
    b.machine.strand? b.strand = some st ∧ st.completed = false ∧ st.frames = h :: fs ∧
    execRow st.reach (Code.rowAt c h.point h.act) b.machine.store [] = .ok store evs ctl

theorem ran (step : stepBy c env m s = some n) (start : m.beginning? y a s = some b) :
    Ran c y a b := by
  obtain ⟨h, head, role, rfl⟩ := beginning_iff.mp start
  obtain ⟨u, es, raw⟩ := stepBy_next step
  obtain ⟨live, ⟨st, look, active⟩, room⟩ := stepStrand_next_shape raw
  have ready := head
  simp only [rowFrame?, look, Option.bind_some] at ready
  split at ready <;> try contradiction
  rename_i empty mode
  rw [stepStrand_row live look active room empty mode] at raw
  cases frames : st.frames with
  | nil => simp [frames] at ready
  | cons g fs =>
    have eq : g = h := by simpa [frames] using ready
    subst g
    have reach : ({ st with steps := st.steps + 1 } : Strand SourcePt).reach = st.reach := rfl
    unfold rowStep at raw
    rw [reach] at raw
    simp only [frames] at raw
    split at raw
    · cases raw
    rename_i store evs ctl executed
    exact ⟨h, st, fs, store, evs, ctl, head, role, rfl, look, active, frames, executed⟩

end CalleeRows
end Kernel
