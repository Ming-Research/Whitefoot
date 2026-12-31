module

public import Whitefoot.CallProof.WriteInputs
public import Whitefoot.CallProof.WriteEndpoints
public import Whitefoot.CallProof.WriteConflicts
public import Whitefoot.SourceRowsProof

/-! # External program writes of taken source members [PAR-1, PAR-4] -/

@[expose] public section


namespace Kernel.CallProof

variable {T K Q : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
  {prog : Prog T K} {c : Started SiteCode} {env : Env} {r : Realization T SourcePt}
  {J : Judges Q} {view : LaunchReading SourcePt Q T}
  {tc : TypeCells T} {typeOf : Q → Option T} {outside : T → Prop}
  {rootTy : Machine SourcePt → Root → Option T} {declared : Machine SourcePt → Root → T → Prop}
  {external : Machine SourcePt → Root → Prop} {listed : Machine SourcePt → Q → Place → Prop}

theorem RedirectRows.memberWritesTyped (D : RedirectRows c env J view)
    (unordered : RowsNameTheirPlaces (P := SourcePt) c env.unordered)
    (live : LiveRootTypes c env rootTy declared)
    (types : MemberDeclarationTypes tc typeOf outside rootTy external listed)
    (places : RowsNameTheirPlaces (P := SourcePt) c env)
    (counted : HandlesAreCounted (P := SourcePt) c env)
    (tails : FirstFramesMakeNoTail c env view.views)
    (grounds : ∀ m g, LaunchingAt c env m g → LaunchGroundsAt J view m g)
    (spared : WritesSpareWords c env view)
    (localFacts : ∀ ms p, RunTo c env ms p → MemberRows c env J view (ms p) →
      ∀ before last, TraceCut (ms p) before last → MemberLocals prog c env r view ms p ∧
        LaunchDeclarations c env view rootTy typeOf listed ms p ∧ WriteSources c env r external ms p) :
    MemberWritesTyped c env view.views (physical c view.views (launchDenotes view)) tc typeOf outside rootTy := by
  have ends : AfterRaceFree c env (fun m => MemberRows c env J view m ∧ RowsStayLocalIn c env m ∧
      (∀ u, PassesThrough c env m u → HandlesCountedIn u) ∧
      FirstFrameTailsIn c (viewsAt c view.views m) env m) :=
    fun m n src reach free step => ⟨D.endpoint m n src reach free step, places m n src reach free step,
      counted m n src reach free step, tails m n src reach free step⟩
  have compare : AccessComparison.Inputs c env :=
    ⟨siteCode_startArgsAreValues c.code, siteCode_guardsNameNoWord c.code, unordered⟩
  apply memberWrites_of_indexed compare live types ends
  intro ms p run facts before last cut t i e a lt event kind write flag j st g xs cs pc y k L free under out
  obtain ⟨end_, rows, counts, tail⟩ := facts
  obtain ⟨data, declarations, sources⟩ := localFacts ms p run end_ before last cut
  have I : MemberInputs c env r J view ms p :=
    ⟨compare.values, rows, data.states, counts, D, grounds, spared, data.joint⟩
  have all := I.writeLayers data.row cut end_ tail
    (I.copy_step data.row end_ data.reserved data.callCopies data.otherCopies) data.other data.calls sources.words
  obtain ⟨n, x, _, made, _⟩ := event.made run lt kind
  have program := end_.program run counts L lt event kind under made flag
  obtain ⟨jt, below⟩ := L.before_access run lt event kind under
  have from_ := end_.actor run L jt lt below made
  have mutable := (external_kind_of_origin data.row lt made program from_ out
    (sources.words t n e.strand x a lt made write program _ _ _ _ _ _ _ _ L jt free below)).resolve_left
      (fun immutable => Bool.noConfusion (write.symm.trans immutable.2))
  obtain ⟨ext, active, unopened⟩ := sources.roots _ _ _ _ _ _ _ _ L free t n e.strand x a jt lt made
    write program below out mutable
  obtain ⟨reading, later⟩ := all t lt n e.strand x a made write program
  refine ⟨ext, fun ty read => write_at_launch (view := view) live types run L jt lt made write program
    below out active ?_ ?_ ?_ ?_ ty read⟩
  · intro u h z w d ju ut prior writes cover
    by_cases copy : CopyRoot a.place.root
    · exact I.copy_writer run cut end_ L free lt made below out copy later ju ut prior writes cover
        (fun named => (all u (Nat.lt_trans ut lt) h z w d prior writes named).2)
    have passed : PassedTo c env r ms p (y, 0) t a.place := by
      refine ⟨copy, mutable.imp_right ?_⟩
      rintro ⟨o, eq⟩
      refine ⟨o, eq, unopened o eq, ?_⟩
      intro created
      apply out
      rw [eq]
      exact List.isPrefixOf_iff_prefix.mpr (created_under_owned run lt created)
    exact (reading.member_writers L from_ passed jt).2 u h z w d ju (.inl ut) prior writes cover
  · intro u h z w d hit
    have bound := hit.within
    have early : u < p := by omega
    exact (all u early h z w d hit.made hit.write hit.program).2 _ _ _ _ _ _ _ _ L hit.after free hit.below
  · intro u mem own writes defn hit
    obtain ⟨key, place, init⟩ :=
      (declarations.entries _ _ _ _ _ _ _ _ L free u mem own writes).1 defn
    rcases hit with unknown | ⟨other, q, placed, selected, cover⟩
    · cases place.symm.trans unknown
    cases Option.some.inj (placed.symm.trans place)
    rw [(ov_covers_iff.mp cover).1]
    exact init q selected
  · intro u mem own writes key original q place logical image path _
    exact (declarations.entries _ _ _ _ _ _ _ _ L free u mem own writes).2
      key original q place logical image path

#print axioms RedirectRows.memberWritesTyped

end Kernel.CallProof
