module

public import Whitefoot.MemberRowReading
public import Whitefoot.RowsAlong
public import Whitefoot.SourceRowsProof.Operands
public import Whitefoot.OwnProofs.NamedMembers
public import Whitefoot.SafetyProof.FirstControl

/-!
# The controls of a member's own statement

A member's statement is no return, and no stage of one, so its row returns to no
caller, transfers nowhere and joins no context; it starts none, since a statement
that does is no member [PAR-1, PAR-2]. Where its row leaves scopes, what it
releases are bindings of the activation that runs it (`ReleasesOf`). These are the
conditions under which the row goes on as the source's does in the activation that
reached the site (`beside_member`).
-/

@[expose] public section


namespace Kernel.MemberEntry

open OwedRows SourceJoins

/-- What a release names is a binding of activation `act`, where it names a
binding. -/
def ReleasesOf (act : ActId) (rel : List (Place × (Owned → List ObjId))) : Prop :=
  ∀ e ∈ rel, ∀ a x, e.1.root = .binding a x → a = act

/-- Every binding taken for one of activation `act`. -/
private def allOf (act : ActId) : Root → Root
  | .binding _ n => .binding act n
  | r => r

private theorem allOf_releases {act : ActId} {rel more : List (Place × (Owned → List ObjId))}
    (same : rel = RowsAlong.releasesRenamed (allOf act) more) : ReleasesOf act rel := by
  intro e mem a x root
  rw [same] at mem
  obtain ⟨⟨⟨r, path⟩, walk⟩, _, rfl⟩ := List.mem_map.mp mem
  change allOf act r = .binding a x at root
  cases r with
  | binding b n => exact (Root.binding.inj root).1.symm
  | _ => cases root

variable {prm : RowParams} {act : ActId}

/-- The reader names an activation only as the owner of its bindings. -/
theorem release_own (rd : RowsAlong.ReaderFollows prm) (pt : SourcePt) (gone : List String) :
    ReleasesOf act (prm.release pt act gone) :=
  allOf_releases (more := prm.release pt act gone)
    (rd.release (f := allOf act) (a := act) (a' := act) (fun _ => rfl) pt gone)

theorem remaining_own (rd : RowsAlong.ReaderFollows prm) {pt : SourcePt} {ended : List String}
    {rest : List (Place × (Owned → List ObjId))} (left : prm.remaining pt act ended = some rest) :
    ReleasesOf act rest := by
  have same := rd.remaining (f := allOf act) (a := act) (a' := act) (fun _ => rfl) pt ended
  rw [left] at same
  exact allOf_releases (Option.some.inj same)

theorem releases_one (x : String) (walk : Owned → List ObjId) : ReleasesOf act [(Place.binding act x, walk)] := by
  intro e mem a y root
  cases List.mem_singleton.mp mem
  exact (Root.binding.inj root).1.symm

private theorem releases_zip {xs : List String} {walks : List (Owned → List ObjId)} :
    ReleasesOf act ((xs.map (Place.binding act)).zip walks) := by
  intro e mem a y root
  obtain ⟨x, _, same⟩ := List.mem_map.mp (List.of_mem_zip (a := e.1) (b := e.2) mem).1
  rw [← same] at root
  exact (Root.binding.inj root).1.symm

/-- The ends of a member's statement: none that leaves the activation or joins
contexts, and its releases are of the activation's own bindings. -/
def Stays (act : ActId) : Control SourcePt → Prop
  | .ret _ | .tail .. | .join _ => False
  | .scopeExit _ rel _ => ReleasesOf act rel
  | _ => True

private theorem stays_edge (rd : RowsAlong.ReaderFollows prm) {f : SourceFn} {pos : SPos} {ph : Nat}
    {made : List String} {target : Option Arrival} {first : List (Place × (Owned → List ObjId))}
    {own : List String} (mine : ReleasesOf act first) :
    RowFinishes (Stays act) (edge (fun q _ => q) prm posInfo f act pos ph made target first own) := by
  refine RowFinishes.of_edge (fun _ => True.intro) fun _ rel _ owed e he => ?_
  rcases owed e he with here | ⟨pt, gone, here⟩
  · exact mine e here
  · exact release_own rd pt gone e here

set_option maxHeartbeats 5000000 in
private theorem stays_statement (rd : RowsAlong.ReaderFollows prm) (src : Source) (pt : SourcePt) (f : SourceFn)
    (pi : PosInfo) (four : pt.phase ≠ 4) (nine : pt.phase ≠ 9) (joined : pt.phase ≠ 14)
    (quiet : ¬ DescribeProof.CanReturn pi.stmt) :
    RowFinishes (Stays act) (stmtRow (fun q _ => q) prm src posInfo pt act f pi) := by
  simp only [stmtRow, routeReturn, callRow, updateRow, takeUpdated, ObjectOp.apply]
  refine RowFinishes.of_ite (fun _ => ?_) (fun _ => ?_)
  repeat' first
    | exact RowFinishes.outside _
    | exact RowFinishes.finish _ True.intro
    | exact (four (by assumption)).elim
    | exact (nine (by assumption)).elim
    | exact (joined (by assumption)).elim
    | exact (quiet (.inl (by assumption))).elim
    | exact (quiet (.inr ⟨by assumption, Option.isSome_iff_exists.mpr ⟨_, by assumption⟩⟩)).elim
    | exact RowFinishes.finish _ (releases_one _ _)
    | exact RowFinishes.finish _ (release_own rd _ _)
    | exact stays_edge rd (fun _ mem => absurd mem List.not_mem_nil)
    | exact stays_edge rd (releases_one _ _)
    | exact stays_edge rd releases_zip
    | (apply RowFinishes.of_targetRow <;> intros <;> trivial)
    | (apply RowFinishes.of_targetUpdateRow <;> intros <;> trivial)
    | (apply RowFinishes.of_startTargetRow <;> intros <;> trivial)
    | (apply RowFinishes.of_propagateCont <;> intro)
    | (apply RowFinishes.of_takeHeld; intro)
    | (apply RowFinishes.of_takeOne; intro)
    | apply RowFinishes.of_writeAll
    | apply RowFinishes.write
    | (apply RowFinishes.consume; intro)
    | (apply RowFinishes.read; intro)
    | (apply RowFinishes.of_withArgs; intro)
    | (with_reducible refine RowFinishes.of_withHandles ?_; intro)
    | (apply RowFinishes.of_withPlace; intro)
    | (apply RowFinishes.of_withAtom; intro)
    | (apply RowFinishes.of_withExpr; intro)
    | (apply RowFinishes.of_withExprs; intro)
    | dsimp only
    | split

private theorem stays_hold (rd : RowsAlong.ReaderFollows prm) (src : Source) (pt : SourcePt) (pi : PosInfo)
    (m : PartMove) (second : Nat) :
    RowFinishes (Stays act) (holdRow (fun q _ => q) prm src pt act pi m second) := by
  unfold holdRow
  split
  · exact .outside _
  · rename_i rest left
    generalize m.held = held
    induction held with
    | nil =>
      simp only [holdAll]
      exact .finish _ (remaining_own rd left)
    | cons entry _ ih =>
      obtain ⟨x, a⟩ := entry
      simp only [holdAll]
      exact RowFinishes.of_withAtom fun v => .write _ v _ ih

variable {c : SiteCode} {pt : SourcePt} {w : MemberAt}

/-- The source's row at a statement of a member stays in its activation. -/
theorem member_stays (rd : RowsAlong.ReaderFollows c.base.params) (stay : MembersStayInRegion c)
    (inside : c.InMember w pt) (steady : Steady c.base.source { pt with caller := none }) (act : ActId) :
    RowFinishes (Stays act)
      (sourceRowOf c.marking.base.params c.base.source posInfo { pt with caller := none } act) := by
  have rd := rd.marking (c := c)
  obtain ⟨member, near, within⟩ := inside
  have fits := steady.2.2
  let p : SourcePt := { pt with caller := none }
  change RowFinishes (Stays act) (sourceRowOf c.marking.base.params c.base.source posInfo p act)
  unfold sourceRowOf sourceRowWith
  have caller : p.caller = none := rfl
  cases fn : c.base.source.fn? p.fn with
  | none => simp only [caller]; exact .outside _
  | some f =>
    cases info : posInfo f p.pos with
    | none => simp only [caller, info]; exact .outside _
    | some pi =>
      simp only [caller, info]
      unfold posInfo at info
      obtain ⟨t, at_, rfl⟩ := Option.map_eq_some_iff.mp info
      have fits := fits f fn
      have no := WaitCalls.no_member_return stay member (near.symm.trans fn) within at_
      have four : p.phase ≠ 4 := fun is => no (fits.final (.inl is) t at_)
      have nine : p.phase ≠ 9 := fun is => no (fits.final (.inr is) t at_)
      have joined : p.phase ≠ 14 := fun is => no ((fits.whole is).2 t at_)
      have quiet : ∀ {scope s}, SourceStarts.Carries scope t.stmt s → ¬ DescribeProof.CanReturn s := by
        intro scope s carries can
        apply no
        rcases can with kind | ⟨kind, rhs⟩
        · exact .inl (carries.prod.symm.trans kind)
        obtain ⟨r, found⟩ := Option.isSome_iff_exists.mp rhs
        have prod : r.prod = "propagate_let_rhs" := by simpa using List.find?_some found
        have here := carries.right (carries.prod.symm.trans kind) (List.mem_of_find?_eq_some found)
        rw [prod] at here
        exact .inr ⟨carries.prod.symm.trans kind, here⟩
      split
      · rename_i stage
        exact (no (.inl (listStage_return stage).1)).elim
      · split
        · exact stays_statement rd _ _ _ _ four nine joined (quiet (scope := []) (.inl rfl))
        · rename_i m moved
          split
          · exact stays_hold rd _ _ _ _ _
          · have phase : ∀ n, n ≠ 0 → p.phase ≠ n → (if p.phase = afterPartMove then 0 else p.phase) ≠ n := by
              intro n some_ other
              split
              · exact some_.symm
              · exact other
            exact stays_statement rd _ _ _ _ (phase 4 (by decide) four) (phase 9 (by decide) nine)
              (phase 14 (by decide) joined) (quiet (.inr ⟨m, statementMove_some moved, rfl⟩))

/-- The source's row at a statement of a member ends with a control the member
can go on from, at points of the source's own. -/
theorem member_ends {ty : SourceTyping} (accepts : sourceRejections c.base.params c.base.source ty = [])
    (follow : SitesFollow c) (texts : ReaderTexts c.base.params c.base.source)
    (rd : RowsAlong.ReaderFollows c.base.params) (stay : MembersStayInRegion c)
    (inside : c.InMember w pt) (steady : Steady c.base.source { pt with caller := none }) (act : ActId) :
    RowFinishes (fun d => NamedSteps.staysInside d = true ∧ d.Onto (Steady c.base.source) ∧
        ∀ ends rel q, d = .scopeExit ends rel q → ReleasesOf act rel)
      (sourceRowOf c.marking.base.params c.base.source posInfo { pt with caller := none } act) := by
  have still : ¬ (sourceOwing c.base.source).starts { pt with caller := none } := by
    rintro ⟨f, t, fn, at_, starts⟩
    have none_ := follow.startless w inside.1 f (inside.2.1.symm.trans fn) pt.pos t inside.2.2 at_
    unfold StartsContext at starts
    rw [none_.1, none_.2] at starts
    rcases starts with starts | starts <;> cases starts
  have onward : RowFinishes (Kernel.Onward c.base.source { pt with caller := none } act)
      (sourceRowOf c.marking.base.params c.base.source posInfo { pt with caller := none } act) :=
    sourceRow_onward (marking_accepts accepts) (RowReasons.marking_texts texts) steady
  refine (finishes_and onward (member_stays rd stay inside steady act)).mono ?_
  rintro d ⟨⟨keeps, onto⟩, own⟩
  refine ⟨?_, onto, ?_⟩
  · cases d with
    | ret _ | tail _ _ _ | join _ => exact own.elim
    | start _ _ dest _ _ => cases dest <;> exact absurd keeps.2.1 still
    | joinOne _ _ => exact absurd keeps.1 still
    | _ => rfl
  · rintro ends rel q rfl
    exact own

#print axioms member_stays
#print axioms member_ends

end Kernel.MemberEntry
