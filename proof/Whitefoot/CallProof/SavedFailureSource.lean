import Whitefoot.CallProof.SavedFailure
import Whitefoot.ReadBodies.Releases

namespace Kernel.CallProof

open ReadBodies (ReadBodies)

private theorem releaseName {Ty : Type} [DecidableEq Ty] {b : Body Ty} {st : AState Ty}
    {scopes : List (List String)} {x : String} {t : Ty} (mem : (x, t) ∈ edgeReleases b st scopes) :
    x ∈ scopes.flatten := by
  obtain ⟨scope, has, selected⟩ := List.mem_flatMap.mp mem
  obtain ⟨name, there, chose⟩ := List.mem_filterMap.mp selected
  have eq : name = x := by
    split at chose <;> try contradiction
    split at chose <;> try contradiction
    exact congrArg Prod.fst (Option.some.inj chose)
  exact List.mem_flatten.mpr ⟨scope, has, eq ▸ List.mem_reverse.mp there⟩

private theorem edgeName {Ty : Type} [DecidableEq Ty] (r : ReadBodies Ty) (pt : SourcePt) (gone : List String)
    {x : String} (mem : x ∈ (r.edge pt gone).2.2.flatten) : x ∈ gone := by
  unfold Kernel.ReadBodies.ReadBodies.edge at mem
  split at mem
  · simp at mem
  · split at mem
    · obtain ⟨scope, has, there⟩ := List.mem_flatten.mp mem
      obtain ⟨name, fromScope, rfl⟩ := List.mem_map.mp has
      rw [List.mem_singleton.mp there]
      exact fromScope
    · simp at mem

/-- The derived release reader releases only bindings in the source edge's
scope list. For a strand with no redirects, excluding the saved name from
that list excludes the saved physical place from every release. -/
theorem savedFailureSourceReleases {Ty : Type} [DecidableEq Ty] (r : ReadBodies Ty) (cells : TypeCells Ty)
    (prm : RowParams) (pt : SourcePt) (act : ActId) (gone : List String) (st : Strand SourcePt)
    (straight : st.redirect = []) (saved : hiddenName "ret0" pt.pos ∉ gone)
    {p : Place} {walk : Owned → List ObjId} (mem : (p, walk) ∈ (r.params cells prm).release pt act gone) :
    (st.reached p).overlaps (st.reached (Place.binding act (hiddenName "ret0" pt.pos))) = false := by
  let data := r.edge pt gone
  change (p, walk) ∈ (edgeReleases data.1 data.2.1 data.2.2).map
    (fun (x, t) => (Place.binding act x, releaseWalk cells t)) at mem
  obtain ⟨⟨name, ty⟩, selected, eq⟩ := List.mem_map.mp mem
  cases eq
  simp only [Strand.reached_nil straight]
  apply ov_overlaps_of_root
  intro same
  have eqName : name = hiddenName "ret0" pt.pos := (Root.binding.inj same).2
  exact saved (eqName ▸ edgeName r pt gone (releaseName selected))

/-- Applying the generated phase-14 row initiates a result-less whole join.
The unbound condition is the existing `RowsRealizeAt` join conjunct. -/
theorem savedFailureSourceJoinEntry {code : SourceCodeK} {env : Env} {m n : Machine SourcePt}
    {s : StrandId} {x : Strand SourcePt} {f : Frame SourcePt} {fn : SourceFn} {pi : PosInfo}
    (running : RunningFrame code env m s x f) (step : stepAt code env m (.strand s) = some n)
    (plain : f.point.caller = none) (found : code.source.fn? f.point.fn = some fn)
    (pos : posInfo fn f.point.pos = some pi) (phase : f.point.phase = 14) (kind : pi.stmt.prod = "let_stmt")
    (starts : startsWhole fn.body = true) (noMove : partMove? pi.scope pi.stmt = none)
    (unbound : joinsTakeUnboundStarts m f (execRow x.reach (Code.rowAt code f.point f.act) m.store []) = true)
    (contexts : ∀ i ∈ f.children, ∃ child, m.strand? i = some child ∧ child.member = false) :
    ∃ y, n.strand? s = some y ∧ y.frames = { f with children := [] } :: x.frames.tail ∧
      y.mode = .joining f.children [] { f.point with phase := 9 } ∧ y.reach = x.reach ∧ y.pending = [] ∧
      ∀ i ∈ f.children, ∃ child, n.strand? i = some child ∧ child.member = false ∧ child.resultTo = none := by
  have row := savedFailureJoinRow code f.point f.act fn pi plain found pos phase kind starts noMove
  apply savedFailureJoinEntry running step (store := m.store) (events := []) _ unbound contexts
  rw [row]
  rfl

/-- The generated row at phase 12 completes the atomic statement before
the failure can proceed to the return edge. -/
theorem savedFailureSourceAtomicEnd (code : SourceCodeK) (pt : SourcePt) (act : ActId)
    (fn : SourceFn) (pi : PosInfo)
    (plain : pt.caller = none) (found : code.source.fn? pt.fn = some fn)
    (pos : posInfo fn pt.pos = some pi) (kind : pi.stmt.prod = "let_stmt")
    (noMove : partMove? pi.scope pi.stmt = none) (phase : pt.phase = 12) :
    Code.rowAt code pt act = .finish (.atomicEnd { pt with phase := 13 }) := by
  change sourceRowOf code.params code.source posInfo pt act = _
  have stage : listStage? code.params code.source pt.fn pi.stmt pt.phase = none := by simp [listStage?, kind]
  simp only [sourceRowOf, sourceRowWith, plain, found, pos, stage, noMove]
  simp only [stmtRow, phase, kind, show ¬ leavePhase 0 ≤ 12 from by decide, ↓reduceIte, plain]

/-- The forwarding activation's generated sink takes precisely its hidden
result binding, with the copy flag supplied by the result's type. -/
theorem savedFailureSourceTake {T : Type} {copy : T → Bool} {ty : T}
    (code : SourceCodeK) (pt : SourcePt) (act : ActId) (fn : SourceFn) (pi : PosInfo)
    (plain : pt.caller = none) (found : code.source.fn? pt.fn = some fn) (pos : posInfo fn pt.pos = some pi)
    (kind : pi.stmt.prod = "let_stmt") (noMove : partMove? pi.scope pi.stmt = none)
    (one : fn.results.length = 1) (copies : code.params.copyResult fn 0 = some (copy ty))
    (phase : pt.phase = 4 ∨ pt.phase = 9 ∧
      (code.params.release pt act (returnScope posInfo fn pi.stmt pt.pos pt.phase
        (takenAt code.params code.source pt.fn fn.body pi.stmt pt.pos pt.phase))).isEmpty = true) :
    TakesToReturn copy [(Place.binding act (hiddenName "ret0" pt.pos), ty)] [] (Code.rowAt code pt act) := by
  let saved := Place.binding act (hiddenName "ret0" pt.pos)
  let done : Held → Row SourcePt := fun h => match ownedAll [h] with
    | some vs => .finish (.ret vs)
    | none => .outside whyReturnRef
  have name : (toString "ret" ++ toString (0 : Nat)) = "ret0" := by decide
  have row : Code.rowAt code pt act = takeOne saved (some (copy ty)) done := by
    change sourceRowOf code.params code.source posInfo pt act = _
    have stage : listStage? code.params code.source pt.fn pi.stmt pt.phase = none := by simp [listStage?, kind]
    simp only [sourceRowOf, sourceRowWith, plain, found, pos, stage, noMove]
    rcases phase with four | ⟨nine, empty⟩
    · simp only [stmtRow, four, kind, one, show ¬ leavePhase 0 ≤ 4 from by decide, ↓reduceIte]
      change takeOne (Place.binding act (hiddenName _ pt.pos)) (code.params.copyResult fn 0) done = _
      simp only [copies, name, saved]
    · rw [nine] at empty
      simp only [stmtRow, nine, kind, one, show ¬ leavePhase 0 ≤ 9 from by decide, empty, ↓reduceIte]
      change takeOne (Place.binding act (hiddenName _ pt.pos)) (code.params.copyResult fn 0) done = _
      simp only [copies, name, saved]
  refine ⟨done, ?_, ?_⟩
  · rw [row]
    cases h : copy ty
    · exact .inl rfl
    · exact .inr ⟨rfl, rfl⟩
  · intro h
    cases h with
    | owned v => rfl
    | ref => exact ⟨whyReturnRef, rfl, by unfold L6Stuck; decide⟩
    | range => exact ⟨whyReturnRef, rfl, by unfold L6Stuck; decide⟩

#print axioms savedFailureSourceReleases
#print axioms savedFailureSourceJoinEntry
#print axioms savedFailureSourceAtomicEnd
#print axioms savedFailureSourceTake

end Kernel.CallProof
