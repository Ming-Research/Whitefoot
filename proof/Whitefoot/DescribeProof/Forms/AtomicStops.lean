import Whitefoot.DescribeProof.Forms.AtomicPhases
import Whitefoot.DescribeProof.Forms.HandleReads

/-!
# Operation failures at an atomic statement's first row (part L8, #2123)

Only the handle walks can reach an undefined operation. The header choice
and the writes of the state bindings have other reasons to stop.
-/

namespace Kernel.FormsProof

open DescribeProof DescribeProof.Formed

private theorem choice_other {prm : RowParams} {source : Source} {pt : SourcePt} {n : Nat} {why : String}
    (error : atomicChoice prm source pt n = .error why) : stuckOwner why ≠ some .operations := by
  unfold atomicChoice at error
  dsimp only at error
  repeat' split at error
  all_goals cases error <;> decide +kernel

private theorem writes_other {r : StrandReach} {c : Control SourcePt} {site : Prop}
    (writes : List (Place × Held)) (t : Store) (acc : List RowEvent) :
    Does r (fun _ _ _ => True) site (writeAll writes (.finish c)) t acc := by
  induction writes generalizing t acc with
  | nil => exact does_finish trivial
  | cons pair rest ih =>
    obtain ⟨p, v⟩ := pair
    refine ⟨fun _ _ _ _ => trivial, ?_⟩
    intro why stop owner
    rw [writeAll, execRow] at stop
    dsimp only at stop
    split at stop
    · exact (ih _ _).2 why stop owner
    · cases stop
      rw [ownership_owns.2.2.2] at owner
      cases owner

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st : State (R.setting src)} {inputs : SValuation → Prop}

private theorem reads_on_edge (H : Here R src m prior s f strand fn s0 st inputs)
    (accepts : R.Accepts src) (reads : R.Reads src)
    (first : f.point.phase = 0) (kind : s0.stmt.prod = "atomic_stmt") :
    ∃ tag acts, handleReads (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
      (s0.stmt.tokens.length * 4 + 8) tag ((atomicTargets s0.stmt).map (·.2)).zipIdx = some acts ∧
      OnEdge R src f st acts := by
  obtain ⟨some_, listed, _⟩ := H.listed accepts reads
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ some_
  obtain ⟨acts, begins, transfer⟩ := listed e he
  have stage : listStage? (R.params src) (R.source src) fn.name s0.stmt f.point.phase = none := by
    simp [listStage?, kind]
  have test : testKind? s0.stmt = none := by simp [testKind?, valueForm?, kind]
  simp only [symEdgesOf, H.stands, stage, Opening.whole_atomic kind] at he
  simp only [stmtEdges, first, early0, test, kind, Option.getD_none, ↓reduceIte] at he
  split at he
  · rename_i b bs handles binds gs entry _ read _ _ _
    unfold mkEdge at he
    obtain ⟨⟨⟨pos, phase⟩, passed⟩, _, rfl⟩ := List.mem_map.1 he
    refine ⟨_, handles, read, ?_⟩
    have prefix_ : ∃ more, (handles ++ binds ++ gs ++
        (leavingRootsBy posInfo fn f.point.pos f.point.phase pos phase []).map Act.leave) = handles ++ more := by
      simp only [List.append_assoc]
      exact ⟨_, rfl⟩
    obtain ⟨more, start⟩ := prefix_
    obtain ⟨after, eq⟩ := begins.1 handles more start (RootTypes.reads_rootless _ read).plain
    exact ⟨after, eq ▸ transfer⟩
  · cases he

theorem atomic_stops (h : DescribePremises w permits src env start received)
    (expressions : ExpressionsTake R src env start m prior)
    (H : Here R src m prior s f strand fn s0 st inputs)
    (first : f.point.phase = 0) (kind : s0.stmt.prod = "atomic_stmt")
    (row : Code.rowAt (R.code src) f.point f.act = sourceRowOf (R.params src) (R.source src) posInfo f.point f.act) :
    ∀ why, execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .stuck why →
      stuckOwner why = some .operations → R.SiteReached src := by
  obtain ⟨tag, acts, made, edge⟩ := reads_on_edge H h.accepts h.reads first kind
  have known := states_referents h.laws (acceptedCodeFormed R src h.accepts h.reads)
    (accepted_wellFormed R src h.accepts h.reads h.laws) _ _ H.state
  have reads := H.evaluates h.laws expressions (tree := s0.stmt)
    (rd := actReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
    (fuel := s0.stmt.tokens.length * 4 + 8) (written := id) (by
      rw [rowReads, H.stands]
      exact List.mem_cons_self)
  obtain ⟨pi, info, stmt, scope, fuels, _⟩ := position_info (pt := f.point) H.stands
  have stage : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = none := by
    simp [listStage?, kind]
  have stood := Stood.start (m := m) (prior := prior) (s := s) (f := f) (st0 := st) (strand := strand) h.validity
  have result : Does strand.reach (fun _ _ _ => True) (R.SiteReached src)
      (Code.rowAt (R.code src) f.point f.act) m.store [] := by
    rw [row, ← H.own] at stood ⊢
    simp only [sourceRowOf, sourceRowWith, H.caller, H.fn_, info, stmt, scope, stage,
      Opening.whole_atomic kind] at stood ⊢
    simp only [stmtRow, first, early0, stmt, kind, scope, fuels, ↓reduceIte] at stood ⊢
    split at stood
    · rename_i why err
      rw [err]
      exact does_outside fun owner => absurd owner (choice_other err)
    · rename_i choice no
      rw [choice, no]
      exact does_outside fun owner => absurd owner (by decide +kernel)
    · rename_i k ro entry choice enter
      rw [choice, enter]
      refine does_handles reads H.reach_plain known ?_ made H.along (by rw [List.nil_append]; exact edge) stood ?_
      · intro p mem
        obtain ⟨seen, place⟩ := KnownReferents.handle_seen h.reads H.mem H.stands kind mem
        exact ⟨.inl (seen.place place), place⟩
      · intro os t acc
        split
        · exact writes_other _ _ _
        · exact does_outside fun owner => absurd owner (by decide +kernel)
  exact result.2

end Kernel.FormsProof
