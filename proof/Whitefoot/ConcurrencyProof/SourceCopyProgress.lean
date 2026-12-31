module

public import Whitefoot.ConcurrencyProof.CopyProgress
public import Whitefoot.ConcurrencyProof.CopyLayer
public import Whitefoot.ConcurrencyProof.CopyWriteback
public import Whitefoot.ConcurrencyProof.SourceStarts
public import Whitefoot.ConcurrencyProof.SourceTargets
public import Whitefoot.ConcurrencyProof.SourceCopyWrites
public import Whitefoot.ConcurrencyProof.SourceCopyValues

/-! # Copy progress for the sites selected by a reader [WAIT-2] -/

@[expose] public section


namespace Kernel.JoinCopies

variable {c : Started SiteCode} {env : Env} {last : Machine SourcePt}

open CallProof

/-- The actor comes from isolation. Source classification only has to
explain the original destination and rule out consumption. -/
theorem IntervalStep.exactPart {Q T : Type} [DecidableEq T] {J : Judges Q}
    {view : LaunchReading SourcePt Q T} {b : MemberSite SourcePt} {z : StrandId}
    {k : MemberKey} {m n : Machine SourcePt} {src : StepSource} {x : CellPart}
    (h : IntervalStep c env last b z k m n src)
    (endpoint : MemberEndpoint c env J view n) (part : x.In b.cells)
    (source : ∀ e ∈ stepEvents m n, ∀ a, e.kind = .access a → a.writes = true →
      CopyOrigin m z e.strand a → x.cell.covers (m.standsFor a.place) = true →
      m.standsFor a.place = x.cell ∧ a.kind ≠ .consume) :
    ∀ e ∈ stepEvents m n, ∀ a, e.kind = .access a → a.writes = true →
      a.place.overlaps (x.copy (z, 0)) = true →
      a.place = x.copy (z, 0) ∧ a.kind ≠ .consume := by
  obtain ⟨ms, t, j, run, before, after, _, _, early, launch⟩ := h.numbered
  rw [← after] at endpoint
  have actors := h.actors x
  rw [← before, ← after] at actors source ⊢
  exact SourceCopyWrites.writesAt endpoint run launch early (Nat.lt_succ_self t) part actors source

#print axioms IntervalStep.exactPart

/-- What the source still has to say of a step in the active subtree of
`z`. Only writes that this member's redirection can carry to its copy of
`x` need a statement. The values matter where the copy is a whole binding. -/
structure SourceWrites (x : CellPart) (z : StrandId) (m n : Machine SourcePt) : Prop where
  whole : ∀ e ∈ stepEvents m n, ∀ a, e.kind = .access a → a.writes = true →
    CopyOrigin m z e.strand a → x.cell.covers (m.standsFor a.place) = true →
    SourceCopyValues.WholeWrite m x e.strand a
  edits : (x.copy (z, 0)).path = [] →
    FrameStep.Edits (fun p w => FrameStep.WrittenAt (stepEvents m n) p w ∧
      (p = x.copy (z, 0) → ∃ v, w = some (.owned v) ∧ Varied.sourceDomain x v))
      (x.copy (z, 0)).root m.store n.store

theorem IntervalStep.sourceWrites {Q T : Type} [DecidableEq T] {J : Judges Q}
    {view : LaunchReading SourcePt Q T} {b : MemberSite SourcePt} {z : StrandId}
    {k : MemberKey} {m n : Machine SourcePt} {src : StepSource} {x : CellPart}
    (h : IntervalStep c env last b z k m n src)
    (endpoint : MemberEndpoint c env J view n) (part : x.In b.cells)
    (source : SourceWrites x z m n) : Writes m n (x.copy (z, 0)) :=
  ⟨h.exactPart endpoint part fun e mem a kind write origin cover =>
      SourceCopyValues.original origin write cover (source.whole e mem a kind write origin cover),
    fun whole _ _ => SourceCopyValues.ownedEdits (source.edits whole)⟩

#print axioms IntervalStep.sourceWrites

/-- The initial machine cannot be joining. Every other candidate for
failure only needs faithfulness at the successor of a race-free prefix. -/
theorem sourceProgress {Q : Type} {J : Judges Q} {views : SourcePt → SiteView Q}
    {den : Machine SourcePt → Denotes Q} {G : SourcePt → Prop}
    (rows : RowsSettle c G)
    (choice : PermittedLaunches c env J views (Machine.start c))
    (faith : AfterRaceFree c env fun m => StepsFaithful c env J (viewsAt c views m) (den m) m)
    (classify : RaceFreeRuns c env → AfterRaceFree c env fun last =>
      ∀ b z k m n src, IntervalStep c env last b z k m n src →
      Lineage.Active m z → z <+: src.concerns → ∀ x : CellPart, x.In b.cells →
      ∀ e f, x.family = .op e f → Writes m n (x.copy (z, 0))) :
    NoneStuckFor c env ["a member's copy holds no value"] := by
  intro free m s why reach stuck mem
  obtain rfl := List.mem_singleton.mp mem
  rcases reach.last with rfl | ⟨u, src, before, step⟩
  · obtain ⟨_, _, _, _, look, mode, _⟩ := SourceStops.missingCopy rows reach stuck
    cases (SerialJoins.start_strand look).1.symm.trans mode
  have faithful := faith u m src before (free u before) step
  exact progress reach (Stops.stuck_at stuck).1 faithful
    (LaunchViews.permittedChoice_viewsAt choice reach)
    (fun _ occ _ _ child => SourceDomains.initial faithful.names occ child)
    (classify free u m src before (free u before) step) rows stuck

#print axioms sourceProgress

end Kernel.JoinCopies
