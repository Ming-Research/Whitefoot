module

public import Whitefoot.ReadProgram.Origins

@[expose] public section


namespace Kernel.ArrivalValues

open DescribeProof ReadyArrivalsProof

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {node : SourcePt → Option (Nat × Nat)} {atNode : Nat → Nat → Option (State (R.setting src))}
  {heads : Nat → Nat → Option String} {val : Machine SourcePt → Frame SourcePt → Valuation}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}


/-- The choice of translation is independent of the run, frame, and valuation. -/
structure TranslatedSites (R : Reader) (src : SourceProgram) (node : SourcePt → Option (Nat × Nat))
    (atNode : Nat → Nat → Option (State (R.setting src))) (heads : Nat → Nat → Option String) where
  same : ∀ p i j, node p = some (i, j) → atNode i j = R.stateAt src (SPt.of p)
  capture : Nat → Nat → State (R.setting src) → Query R.BodyTy → Option Obligation
  origin : AnswerOrigin (R.bodies src) (R.answers src) (R.derives src) heads atNode capture

section
attribute [local irreducible] ReadProgram.project

/-- The sites of an accepted program, whose own capture function comes at each
node from the function, body part, boundary and operand table of that node. -/
theorem captured_sites {g : ReadProgram.Given} {std : Modules.DirId}
    (accepted : (ReadProgram.reader g std).Accepts src) :
    let r := ReadProgram.project g src
    ∃ sites : TranslatedSites (ReadProgram.reader g std) src (r.code.nodeOf r.calls.points.bodies) r.atNode r.heads,
      ∀ i j, ReadProgram.CaptureAt r i j (sites.capture i j) := by
  intro r
  obtain ⟨capture,origin,captured⟩ := ReadProgram.captured_origin accepted
  let sites : TranslatedSites (ReadProgram.reader g std) src
      (r.code.nodeOf r.calls.points.bodies) r.atNode r.heads := ⟨ReadProgram.same g std src,capture,origin⟩
  exact ⟨sites,captured⟩

open ReadProgram in
theorem translated_sites {g : ReadProgram.Given} {std : Modules.DirId} (accepted : (reader g std).Accepts src) :
    let r := ReadProgram.project g src
    Nonempty (TranslatedSites (reader g std) src (r.code.nodeOf r.calls.points.bodies) r.atNode r.heads) := by
  obtain ⟨sites,_⟩ := captured_sites accepted
  exact ⟨sites⟩

end

/-- The inputs and physical observations of one running frame. In particular
the valuation for the header is chosen before the question or key extension. -/
def TranslationObserved (sites : TranslatedSites R src node atNode heads) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) (val : Machine SourcePt → Frame SourcePt → Valuation)
    (s : StrandId) (f : Frame SourcePt) (i j : Nat) : Prop :=
  let a := R.reading src m prior s f
  ∃ st, R.stateAt src (SPt.of f.point) = some st ∧ ∃ inputs acts u,
    R.Standing src m prior s f.readAct (SPt.of f.point) a inputs ∧
    (SPt.of f.point, some st, acts) ∈ (R.symbolic src).transfers (R.derives src) ∧
    inputs u ∧ CoversUnder (R.setting src) st a u ∧ st.WellFormed = true ∧
    (∀ x, ((R.setting src).constant x).isSome = true → (a.store.get? ⟨.constant x, []⟩).isSome = true) ∧
    ConstantsInStore (R.setting src).toRelSetting (a.frameOf st) ∧
    QuestionReads (R.cells src) (R.bodies src) (R.answers src) (R.derives src) sites.capture i j st a u f.act (val m f) ∧
    HeaderInputs (R.cells src) (R.bodies src) heads (R.answers src) i j st a u f.act (val m f)

/-- The local premises passed by the prefix induction. No whole-execution
ownership or call answer is required. -/
structure TranslatedPrefix (sites : TranslatedSites R src node atNode heads) (env : Env) (start : EntryStart)
    (received : start.Formed) (m : Machine SourcePt) (prior : List (Machine SourcePt))
    (val : Machine SourcePt → Frame SourcePt → Valuation) : Prop where
  laws : StateLaws (R.setting src)
  counts : ∀ z : Int, inRange 64 false z = true →
    (R.setting src).typed (.int 64 false z) ((R.setting src).int 64 false) = true
  sound : DerivesSound (R.setting src) (R.derives src)
  select : SelectsReferences R src env start m prior
  frames : NoneTaken m → ∀ s y f i j, RunningFrame (R.started src start received) env m s y f →
    node f.point = some (i, j) → (R.stateAt src (SPt.of f.point)).isSome = true → TranslationObserved sites m prior val s f i j

variable {sites : TranslatedSites R src node atNode heads}


theorem TranslatedPrefix.answers (reads : TranslatedPrefix sites env start received m prior val)
    (ordered : NoneTaken m) :
    StateAnswersAt (R.started src start received) env (R.cells src) (R.answers src) node val m := by
  apply sites.origin.answers reads.sound
  intro s y f i j run point present
  rw [sites.same _ _ _ point] at present
  obtain ⟨st,state,inputs,acts,u,standing,transfer,admitted,cover,wf,stand,folds,rows,header⟩ :=
    reads.frames ordered s y f i j run point present
  have selecting := selectingAt reads.select standing transfer state admitted cover
  have pt : AtPoint st (R.reading src m prior s f) u :=
    ⟨reads.laws,reads.counts,wf,cover,stand,folds,selecting⟩
  exact ⟨st,_,u,(sites.same _ _ _ point).trans state,rfl,pt,rows,header⟩

theorem TranslatedPrefix.withRows {K : Type} [TypeSys R.BodyTy] [ContractReads K]
    {prog : Prog R.BodyTy K} {r : Realization R.BodyTy SourcePt} {e : EntryCall R.BodyTy}
    {ms : Nat → Machine SourcePt} {n : Nat} {vm : ViewMap}
    (reads : TranslatedPrefix sites env start received (ms n) (PrefixInduction.prior ms n) val)
    (rows : CallProof.Setting prog (R.started src start received) r env e ms n)
    (plain : CoversUnkeyed prog r) (ordered : NoneTaken (ms n))
    (alike : NodesAlike (R.cells src) (R.answers src) prog r vm node val) :
    @ProvesHoldsAt R.BodyTy (Started SiteCode) SourcePt _ (PointReading.own SourcePt)
      (R.started src start received) env (R.cells src) (R.answers src) node val (ms n) :=
  CallProof.everyAnswer rows plain ordered alike (reads.answers ordered)

end Kernel.ArrivalValues
