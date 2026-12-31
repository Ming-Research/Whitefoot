module

public import Whitefoot.DescribeProof.MemberDeclared

/-!
# No slot of a source activation has an opened state's name (part L8, #2350)

The symbolic code reads the state an atomic statement opens under a key no
binding of the source has. At each machine of an actual execution, a source
function's activation has no slot under such a name (`slotsEmpty`). Only an
activation of a definition the library supplies may have one, by the name of a
parameter, and an activation keeps the function it runs from its first step on.
-/

@[expose] public section


namespace Kernel.DescribeProof.MemberStacks

open RowReasons SourceJoins RunRegions RowTargets ReadyArrivalsProof

variable {b : Started SiteCode} {env : Env} {ty : SourceTyping} {ms : Nat → Machine SourcePt} {j : Nat}
  {σ : StateSetting} {sp : SourceStateParams σ} {consts : List (String × Owned)}
  {y : Strand SourcePt} {g : Frame SourcePt} {fn : SourceFn}

private theorem role_of {x : Strand SourcePt} {f : Frame SourcePt} (mode : x.mode = .run)
    (hf : f ∈ x.frames) :
    (f.act, placeOf b.code f.point) ∈ MemberRoles.rolesBy (placeOf b.code) x.mode x.frames := by
  rw [mode]
  exact List.mem_map.mpr ⟨f, hf, rfl⟩

/-- An activation that runs a source function at a later machine runs no
definition of the library at an earlier one. -/
private theorem source_before {u v : Machine SourcePt} {x : Strand SourcePt} {f : Frame SourcePt}
    (settle : RowsSettle b b.code.Good) (keeps : MemberRoles.RowsKeep b (placeOf b.code) (fun _ => True))
    (reach : Reaches b env (Machine.start b) u) (path : Reaches b env u v) (live : v.ended = none)
    (hy : y ∈ v.strands) (mode : y.mode = .run) (hg : g ∈ y.frames) (runs : fnOf b.code g.point = some fn)
    (hx : x ∈ u.strands) (moving : x.mode = .run) (hf : f ∈ x.frames) (foreign : Foreign b.code f.point) :
    f.act ≠ g.act := by
  intro same
  have inv := FrameReach.struct_reaches reach
  have mine := role_of (b := b) moving hf
  have there : FrameStep.Allocated u f.act := by
    refine inv.allocated hx (List.mem_append_left _ ?_)
    have acts := List.mem_map_of_mem (f := Prod.fst) mine
    rw [MemberRoles.roleActs] at acts
    exact acts
  obtain ⟨z, hz, _, role⟩ := MemberRoles.earlierRole settle keeps reach path live hy
    (role_of (b := b) mode hg) (same ▸ there)
  rw [same] at mine
  have eq := congrArg Prod.fst (MemberRoles.oneRole inv hx hz mine role)
  have eq : fnOf b.code f.point = fnOf b.code g.point := eq
  rw [runs] at eq
  unfold fnOf at eq
  rw [memberOf_plain foreign.1] at eq
  have eq : b.code.base.source.fn? f.point.fn = some fn := eq
  rw [foreign.2] at eq
  cases eq

/-- An activation that runs a source function has no slot under an opened
state's name. -/
theorem slotsEmpty (accepts : sourceRejections b.code.base.params b.code.base.source ty = [])
    (formed : SitesFormed b.code) (texts : ReaderTexts b.code.base.params b.code.base.source)
    (once : ty.SettlesAsRows b.code.base.params b.code.base.source)
    (names : ReaderNames b.code.base.params b.code.base.source)
    (store : BorrowsStorage b.code.base.source b.code.base.params)
    (reads : StateReading b.code.base.source b.code.base.params sp consts)
    (entry : (Code.entryStart (P := SourcePt) b).Formed)
    (caller : (Code.entryStart (P := SourcePt) b).CallerPlain)
    (args : ∀ a ∈ (Code.entryStart (P := SourcePt) b).args, namesOpened a.1 = false)
    (rows : RowsStayLocalIn b env (ms j)) (run : RunTo b env ms j)
    (none_ : NoneTaken (ms j)) (live : (ms j).ended = none)
    (hy : y ∈ (ms j).strands) (mode : y.mode = .run) (hg : g ∈ y.frames) (runs : fnOf b.code g.point = some fn)
    {n : String} (opened : namesOpened n = true) : (ms j).store.root? (.binding g.act n) = none := by
  have settle := siteCode_rowsSettle (c := b) accepts formed (sitesFollow_of_formed formed) texts once
  have keeps := places_keep accepts formed texts once
  suffices ∀ i, i ≤ j → (ms i).Unopened (fun a => a ≠ g.act) from
    (this j (Nat.le_refl _)).store g.act n opened fun ne => ne rfl
  intro i
  induction i with
  | zero =>
    intro _
    rw [run.1]
    exact Machine.Unopened.start caller args
  | succ i ih =>
    intro le
    have prior := Nat.le_of_lt (show i < j from le)
    obtain ⟨src, step⟩ := run.2 i le
    have ra := run.started prior
    have path := run.reaches prior (Nat.le_refl j)
    have early := none_.before ra path
    have going := running_of_stepAt step
    have local_ := MemberRestriction.localRows path rows
    have copies := (copiesAndTargets accepts formed texts once entry local_ (run.before prior) early going).1
    have old := declaredTargets accepts formed texts once names store reads entry caller local_ (run.before prior)
      early going
    refine Machine.Unopened.step (Y := Foreign b.code) (located accepts formed texts once ra early).straight ?_
      (FrameReach.struct_reaches (run.started le)).nd ?_ step (ih prior)
    · intro st f fs t evs ctl hst going fr ran
      have kept := machine_rows accepts formed texts once names store reads ra early copies old hst going fr ran
      exact ⟨kept.slots _ (ih prior).store, kept.names⟩
    · intro x hx moving f hf foreign
      exact source_before settle keeps (run.started le) (run.reaches le (Nat.le_refl j)) live hy mode hg runs hx
        moving hf foreign

#print axioms slotsEmpty

end Kernel.DescribeProof.MemberStacks
