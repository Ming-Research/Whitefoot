module

public import Whitefoot.DescribeProof.OwnWriteApart
public import Whitefoot.EntryReturnStatements
public import Whitefoot.StateProof.EntryApart

/-!
# Separation for continuation writes to ordinary bindings
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open StateProof StateProof.UnderRow FormalsApart OwnWriteApart

variable {σ : StateSetting} {st : State σ} {a : ArrivalAt σ} {v : SValuation}

theorem nonwriting_apart {act : Act σ} (no : act.writes = false) :
    WriteBackApart st v a act := by
  cases act <;> first | exact True.intro | cases no

private theorem ordinary_root {r : String} {base p : Place} {path : SPath}
    (ordinary : st.formal? r = none) (here : v.place r = some base)
    (found : placeUnder σ st v r path = some p) : p.root = base.root := by
  have plain : st.projectionOf r = none := by
    cases proj : st.projectionOf r with
    | none => rfl
    | some ref =>
      obtain ⟨_, formal, _⟩ := projection_formal proj
      rw [ordinary] at formal
      cases formal
  unfold placeUnder placeAtPath at found
  rw [here] at found
  cases version : st.rootVer r with
  | none => rw [version] at found; cases found
  | some old =>
    rw [version] at found
    simp only [plain] at found
    split at found
    · cases found
      rfl
    · split at found
      · obtain ⟨⟨_, _⟩, _, eq⟩ := Option.bind_eq_some_iff.mp found
        split at eq <;> cases eq
        rfl
      · cases found

/-- The valuation already covers every formal at this cut. Use those
typed observations even when the continuation has no actual result. -/
theorem ordinary_writeback (laws : StateLaws σ) (cov : CoversUnder σ st a v)
    (rooted : st.formalsRooted = true) {r : String} {base : Place}
    (ordinary : st.formal? r = none) (here : a.place r = some base)
    (off : ∀ other, r ≠ other → ∀ q, a.place other = some q → base.root ≠ q.root)
    (path : SPath) (kind : WriteKind) (ver : String) :
    WriteBackApart st v a (.write r path kind ver) := by
  intro p found
  have root := ordinary_root ordinary (show v.place r = some base by rw [cov.2.1, here]) found
  refine ⟨by simp [attributedWrite, ordinary], List.all_eq_true.mpr fun ⟨other, version⟩ mem => ?_⟩
  show (other == r || match st.formal? other with
    | none => (a.place other).all fun q => !q.overlaps p
    | some d => protectedApart st a d version p) = true
  by_cases same : other = r
  · simp [same]
  rw [beq_eq_false_iff_ne.mpr same, Bool.false_or]
  obtain ⟨q, place, agree⟩ := cov.2.2.2.1 (other, version) mem
  dsimp only at place agree
  have ne : p.root ≠ q.root := by rw [root]; exact off other (Ne.symm same) q place
  cases hd : st.formal? other with
  | none => simp [place, apart_of_root (Ne.symm ne)]
  | some d =>
    unfold RootAgreement at agree
    rw [hd] at agree
    dsimp only at agree
    obtain ⟨c, ty, parts⟩ := Iterations.formalParts_of laws agree
    obtain ⟨cap, idx⟩ := CallWrites.formal_frame cov rooted mem hd parts
    refine protectedApart_of cap parts.verTy ?_ ?_
    · intro y hy
      change y ∈ (observedEach st d (a.inputs d) a.entry ty (captureContents a.store c)).flatten at hy
      unfold observedEach at hy
      rw [idx] at hy
      obtain ⟨ps, hps, member⟩ := List.mem_flatten.mp hy
      exact parts.typed ps hps y member
    · intro y _ _ z hz
      obtain ⟨e, he, eq⟩ := StateProof.EntryApart.physical_root hz
      refine Spared.of_apart (apart_of_root ?_)
      rw [eq, (ov_covers_iff.mp (held_covered parts.held e he)).1]
      exact ne

/-- Both consumption and assignment use the placement at the given
continuation cut. Neither requires a value to have been put there. -/
theorem binding_writeback {R : Reader} {w : Witness R} {src : SourceProgram}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    {body : Body R.BodyTy} {fn : Fn R.BodyTy R.Clause} {b : BodyView R.BodyTy} {n : Nat}
    {o : OverlapAt R.BodyTy} {rt : Root → Option R.BodyTy}
    {state : State (R.setting src)} {atCut : ArrivalAt (R.setting src)}
    (reach : ParametersReach R w src m prior s f body fn b n o rt)
    (outside : EntryRecords.OutsideRefs (R.reading src m prior s f).entry f.readAct)
    (placed : RootsPlaced R src m prior s f atCut) (laws : StateLaws (R.setting src))
    (cov : CoversUnder (R.setting src) state atCut v) (rooted : state.formalsRooted = true)
    {r : String} (ordinary : state.formal? r = none) (binding : referentBinding r = none)
    (path : SPath) (kind : WriteKind) (ver : String) :
    WriteBackApart state v atCut (.write r path kind ver) := by
  have here := value_place placed binding
  refine ordinary_writeback laws cov rooted ordinary here ?_ path kind ver
  intro other ne q found
  cases ref : referentBinding other with
  | none =>
    rw [value_place placed ref] at found
    cases found
    exact fun same => ne (Root.binding.inj same).2
  | some name => exact value_state reach outside placed binding ref here found

end Kernel.DescribeProof.Returns
