module

public import Whitefoot.CallProof.WriteInputs
public import Whitefoot.CallProof.WriteEndpoints
public import Whitefoot.CallProof.WriteLifetimes
public import Whitefoot.CallProof.WriteWriters
public import Whitefoot.ConcurrencyProof.WordCalls
public import Whitefoot.SourceRowsProof

/-! # External program writes of taken source members [PAR-1, PAR-4]

Each covering write after the launch is the member's own (`cover_writers`).
The shortest one since the last completed installation has a source, whose
place is typed where the walk starts, in a copy by the declaration read at
its creation. `memberWrites_of_indexed` carries the result to the path the
step was asked about. -/

@[expose] public section


namespace Kernel.CallProof

variable {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
  {prog : Prog T K} {c : Started SiteCode} {env : Env} {r : Realization T SourcePt}
  {J : Judges SitePlace} {view : LaunchReading SourcePt SitePlace T}
  {tc : TypeCells T} {typeOf : SitePlace → Option T} {outside : T → Prop}
  {rootTy : Machine SourcePt → Root → Option T} {declared : Machine SourcePt → Root → T → Prop}
  {external : Machine SourcePt → Root → Prop} {listed : Machine SourcePt → SitePlace → Place → Prop}

/-- The caller chooses which facts of an endpoint (`H`) the local inputs
may use. `creations` gives the origin of each one-word cell a member
accesses. That word calls are told is no input. -/
theorem RedirectRows.memberWritesTyped {H : Machine SourcePt → Prop} (D : RedirectRows c env J view)
    (ends : AfterRaceFree c env H)
    (unordered : RowsNameTheirPlaces (P := SourcePt) c env.unordered)
    (live : LiveRootTypes c env rootTy declared)
    (types : MemberDeclarationTypes tc typeOf outside rootTy external listed)
    (places : RowsNameTheirPlaces (P := SourcePt) c env)
    (counted : HandlesAreCounted (P := SourcePt) c env)
    (creations : WordOrigins.WordInputs c env J view.views tc)
    (tails : FirstFramesMakeNoTail c env view.views)
    (launchFacts : LaunchFactsHold c env J view) (own7 : SeparatesAsOwn7 c.code J view)
    (grounds : ∀ m g, LaunchingAt c env m g → LaunchGroundsAt J view m g)
    (spared : WritesSpareWords c env view)
    (localFacts : ∀ ms p, RunTo c env ms p → H (ms p) →
      ∀ before last, TraceCut (ms p) before last → MemberLocals prog c env r J view ms p ∧
        WriteSources c env view typeOf rootTy declared external listed ms p) :
    MemberWritesTyped c env view.views (physical c view.views (launchDenotes view)) tc typeOf outside rootTy := by
  have facts : AfterRaceFree c env (fun m => H m ∧ MemberRows c env J view m ∧ RowsStayLocalIn c env m ∧
      (∀ u, PassesThrough c env m u → HandlesCountedIn u) ∧
      FirstFrameTailsIn c (viewsAt c view.views m) env m ∧
      ∃ decl, WordOrigins.History c env m tc decl ∧
        WordOrigins.Regions c env J (viewsAt c view.views m) m tc decl) := by
    intro m n src reach free step
    obtain ⟨decl, _, _, _, _, _, history, regions, _⟩ :=
      creations.historyAt reach free step (places m n src reach free step)
        fun u _ _ on => counted m n src reach free step u ⟨on.before, .step _ _ _ _ on.step on.after⟩
    exact ⟨ends m n src reach free step, D.endpoint m n src reach free step,
      places m n src reach free step, counted m n src reach free step, tails m n src reach free step,
      decl, history, regions⟩
  have compare : AccessComparison.Inputs c env :=
    ⟨siteCode_startArgsAreValues c.code, siteCode_guardsNameNoWord c.code, unordered⟩
  apply memberWrites_of_indexed compare live types facts
  intro ms p run here before last cut t i e a lt event kind write flag j st g xs cs pc y k L free under out
  obtain ⟨chosen, end_, rows, counts, tail, _, history, regions⟩ := here
  have words : ∀ t n s x a, t < p → MadeAt ms t n s x a → WordOriginAt c env ms p t s a :=
    fun _ _ _ _ _ lt made => WordOrigins.wordOriginAt run end_.1.1 end_.2.2 history regions lt made
  obtain ⟨data, sources⟩ := localFacts ms p run chosen before last cut
  have I : MemberInputs c env r J view ms p :=
    ⟨compare.values, rows, data.states, counts, D, grounds, spared, data.joint⟩
  have all := I.writeLayers data.row cut end_ tail
    (data.mixed.keeps cut end_ (run.launchFacts D.cells launchFacts) own7)
    (I.copy_step data.row end_ data.reserved data.callCopies data.otherCopies) data.other data.calls data.returns
    fun t n s x a lt made _ _ => words t n s x a lt made
  obtain ⟨n, x, _, made, _⟩ := event.made run lt kind
  have program := end_.program run counts L lt event kind under made flag
  obtain ⟨jt, below⟩ := L.before_access run lt event kind under
  have from_ := end_.actor run L jt lt below made
  have mutable := (external_kind_of_origin data.row lt made program from_ out
    (words t n e.strand x a lt made _ _ _ _ _ _ _ _ L jt free below)).resolve_left
      (fun immutable => Bool.noConfusion (write.symm.trans immutable.2))
  have far : OutsideWrite c env ms p j t n e.strand y x a := ⟨jt, lt, made, write, program, below, out, mutable⟩
  obtain ⟨ext, born⟩ := sources.roots _ _ _ _ _ _ _ _ L free _ _ _ _ _ far
  have first : a.place.root.inLifetime (ms j) := by
    rcases mutable with ⟨act, name, root, _⟩ | ⟨o, root⟩
    · have stood := born act name root
      rw [root]
      exact stood
    · exact I.state_at_launch end_ run L jt lt below made write program root out
  have active : ∀ i, j ≤ i → i ≤ t → a.place.root.inLifetime (ms i) := fun i lo hi =>
    lifetime_between run lo hi (Nat.le_of_lt lt) first (types.roots _ _ ext).1
  have writers := I.cover_writers run cut end_ L jt lt made write program below out
    (mutable.imp_left fun ⟨act, name, root, _⟩ => ⟨act, name, root⟩)
    fun u ut h z w d prior writes named => (all u (Nat.lt_of_le_of_lt ut lt) h z w d prior writes named).2
  obtain ⟨copies⟩ := sources.copies
  obtain ⟨ctx, member, frames, statements⟩ :=
    sources.statements _ _ _ _ _ _ _ _ L free _ (List.getElem?_eq_getElem L.index)
  refine ⟨ext, fun ty read => ?_⟩
  refine L.write_at_launch run jt lt made write program below writers (xs[k.index]'L.index).1
    D.cells free live types read active ?_
  intro d u m z v b latest hit shortest
  exact (statements.source frames member L run end_ far read latest hit shortest).imp_right
    fun ran => ran.source L run rows end_ live types copies D.cells free

#print axioms RedirectRows.memberWritesTyped

end Kernel.CallProof
