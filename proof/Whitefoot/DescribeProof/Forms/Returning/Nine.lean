module

public import Whitefoot.DescribeProof.Forms.Returning.Waiting

/-!
# The return after a join (#2124)

With no remaining release the row returns to the caller. Otherwise the
strand owes the releases and the next row reads the same return slots.
At phases 9 and 4 the scopes agree, also outside a completed atomic block.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs : SValuation → Prop}

theorem Here.nine_step (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior))
    (expressions : ExpressionsTake R src env start m prior) (writes : WritesTake R src env start m prior)
    {pi : PosInfo} {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree}
    (read : ReadAt (R.params src) (R.stateParams src) (R.source src) fn f.point s0 pi rd fuel written)
    (phase : f.point.phase = 9)
    (kind : s0.stmt.prod = "return_stmt" ∨ s0.stmt.prod = "let_stmt" ∧ hasNode s0.stmt.kids "propagate_let_rhs" = true)
    (after : bindsAfter pi.stmt = bindsAfter s0) (jumps : PlainJump R src m f strand) :
    ReturningStep R src m prior s f strand fn st0 inputs := by
  by_cases last : GivesBack (R.params src) (R.source src) fn f.point pi.stmt
  · exact h.last_step premises free ex read last jumps
  refine ⟨fun _ => by rw [phase]; decide, ?_⟩
  rcases h.source_or_blocked (by rw [phase]; decide) jumps with ⟨role, source⟩ | blocked
  case inr => exact blocked _ _
  have row := h.atRow role premises.static expressions writes read
  have begun := h.begun premises.validity source read
  have point : f.point = ⟨fn.name, f.point.pos, 9, none⟩ :=
    RootTypes.source_same h.named rfl phase h.caller
  have state := h.state
  rw [point] at row begun state last
  have each := premises.reads.places.releases
  let slots := takenAt (R.params src) (R.source src) fn.name fn.body pi.stmt f.point.pos 9
  have owed : ((R.params src).release ⟨fn.name, f.point.pos, 9, none⟩ ([], 0)
      (returnScope posInfo fn pi.stmt f.point.pos 9 slots)).isEmpty = false :=
    Bool.eq_false_iff.2 fun empty => last (.inr ⟨rfl, empty⟩)
  have owes := owed
  rw [owes_same each _ ([], 0) f.readAct] at owes
  have noGive : s0.stmt.prod ≠ "give_stmt" := by
    rcases kind with k | ⟨k, _⟩ <;> rw [k] <;> decide
  have inside : ∀ x ∈ slots, x ∈ slotNames fn f.point.pos ++
      takenNames (R.params src) (R.source src) fn.name pi.stmt f.point.pos := by
    intro x mem
    apply List.mem_append_right
    unfold slots takenAt at mem
    split at mem
    · exact mem
    · cases mem
  have reserved := fun x mem => (kept_own (inside x mem)).reserved
  have present := Scope.scope_has premises.accepts premises.reads premises.laws h.mem h.stands kind after
    (by decide) (by decide) (by decide) state
  have stays : ∀ x ∈ returnScope posInfo fn pi.stmt f.point.pos 9 [], HasRoot st0 x → ∀ next,
      R.stateAt src (SPt.of { fn := fn.name, pos := f.point.pos, phase := 4 }) = some next →
        (next.rootVer x).isSome = true := by
    intro x mem _ next found
    refine Scope.root_version (Scope.scope_has premises.accepts premises.reads premises.laws h.mem h.stands
      kind after (phase := 4) (by decide) (by decide) (by decide) found x ?_)
    unfold returnScope at mem ⊢
    rw [later_scope (p := 9) (q := 4) (.inr rfl) (.inr rfl)] at mem
    exact mem
  have takes := releasing_takes row h.stands noGive each (slots := slots) rfl owes
    (fun x mem => h.return_off premises x (inside x mem)) reserved present
    (fun x mem => by
      rw [emit_none]
      exact reserved_unreferred (reached_plain premises free (newest_reached ex)) (reserved x mem))
    (fun x mem => (pointScope_own (params_own premises.reads h.mem) f.point.pos 9 x
      (Scope.return_scope h.stands after mem).1).1) stays begun
  rw [source, read.row, read.edges, ← h.own, point]
  refine ⟨?_, takes.2⟩
  intro t events c ran _
  refine .inl (h.quiet_slots premises (by rw [phase]; rfl) ?_ row.listed ?_ (takes.1 _ _ _ ran))
  · intro e mem
    unfold slots at owed
    rw [releasing_edges owed, mkEdge_here h.stands (later_quiet h.stands noGive (.inr rfl) (.inr rfl))] at mem
    obtain rfl := List.mem_singleton.1 mem
    exact ⟨rfl, h.named.symm, rfl, .inl rfl, rfl⟩
  · unfold slots at owes
    simp only [stmtRow, early9, owes, Bool.false_eq_true, ↓reduceIte] at ran
    cases ran
    intro root v
    refine saved_before _ ?_
    intro p mem
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 mem
    obtain ⟨_, _, eq⟩ := row.released _ _ x hx
    rw [eq]
    rfl

end Kernel.FormsProof
