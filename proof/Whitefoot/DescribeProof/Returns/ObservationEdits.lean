module

public import Whitefoot.DescribeProof.ReferentVersions.Separation
public import Whitefoot.DescribeProof.ReferencesSelect.WalksKept

/-!
# Read cuts through one edit before a call (#2315)

The paired edits already suffice for comparison. The stronger fact
that the target held an owned value is used for typing in Values.lean.
For a projection the only strict prefix of a cut is the empty path,
whose shape the listed write at the call supplies.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.Writes StateProof.Growing DescribeProof.FormalsApart

variable {x x' y w w' : Option Owned} {q u : Path} {s t : Store} {p z : Place} {c : Option Held}

private theorem shape_off (edit : Put q y x x') (off : ¬ q <+: u) :
    shapeAt x' u = shapeAt x u := by
  rcases edit with ⟨rfl, _⟩ | ⟨_, _, rfl, rfl, _, set⟩
  · exact absurd List.nil_prefix off
  exact DescribeProof.ReferencesSelect.shape_put set off

private theorem paired_shape (left : Put q y x x') (right : Put q y w w')
    (same : shapeAt x u = shapeAt w u) : shapeAt x' u = shapeAt w' u := by
  by_cases pre : q <+: u
  · obtain ⟨tail, rfl⟩ := pre
    unfold shapeAt
    rw [CallWrites.at_append, CallWrites.at_append w', (FollowsProof.put_at left).1, (FollowsProof.put_at right).1]
  rw [shape_off left pre, shape_off right pre, same]

theorem store_shape_off (put : s.put p c = some t) (off : p.covers z = false) :
    (ownedAt t z).map Owned.shape = (ownedAt s z).map Owned.shape := by
  cases ov : p.overlaps z with
  | false => rw [ownedAt_eq, ownedAt_eq, get?_put_apart put ov]
  | true =>
    have over : z.covers p = true := by
      rw [Place.overlaps, off, Bool.false_or] at ov
      exact ov
    obtain ⟨hr, tail, ht⟩ := ov_covers_iff.mp over
    obtain ⟨pr, pp⟩ := p
    obtain ⟨zr, zp⟩ := z
    change pr = zr at hr
    change zp ++ tail = pp at ht
    subst pr pp
    have edit := written_put (store_written (r := zr) (path := zp) (q := tail) put)
    rw [← ownedAt_eq, ← ownedAt_eq] at edit
    have ne : ¬ tail <+: [] := by
      intro pre
      obtain rfl := List.prefix_nil.mp pre
      rw [List.append_nil, ov_covers_refl] at off
      cases off
    simpa only [CallWrites.shapeAt_nil] using shape_off edit ne

abbrev CutFamily := Held → RowEntry → Prop

def standardCuts (row : List RowEntry) : CutFamily := fun _ => ProtectedCut row

/-- Either every foreign write misses the selected path, or the two
stores agree there and at the shapes leading to it. -/
def CutStep {σ : StateSetting} {α : Type} (cuts : CutFamily) (body : Body α) (act : ActId)
    (st : State σ) (a b : ArrivalAt σ) : Prop :=
  ∀ r d, st.formal? r = some d → ∀ h, a.capture d = some h → ∀ e, cuts h e → e.path.param = d.parameter →
    (∀ q z, CutPath e h q z → ∀ f ∈ body.row, f.cat = .writes → e.path.param ≠ f.path.param →
      ∀ p, UnderEntry a.entry act f p → UnderEntry a.entry act e z → p.overlaps z = false) ∨
    ((∀ q z, CutPath e h q z → ownedAt a.store z = ownedAt b.store z) ∧
      ∀ base ks, h = .ref base ks → ∀ y : Path, y <+: e.path.below → y ≠ e.path.below →
        shapeAt (ownedAt a.store base) y = shapeAt (ownedAt b.store base) y)

theorem standard_step {σ : StateSetting} {α : Type} {body : Body α} {act : ActId}
    {st : State σ} {a b : ArrivalAt σ} (apart : ParameterWritesApart a.entry body act) :
    CutStep (standardCuts body.row) body act st a b := by
  intro r d formal h cap e safe name
  exact .inl fun _ z _ f hf cat ne p => apart f hf cat e (safe f hf cat ne) ne p z

/-- Keep agreement on read entries too, for the parameters tracked
by a write. Store the shapes above ordinary cuts separately. -/
def CutsAgree (cuts : CutFamily) (row : List RowEntry) (s : Store) (r : String) (d : FormalReads)
    (h : Held) (x : Option Owned) : Prop :=
  Tracked row (fun _ => False) r d → ∀ e, cuts h e → e.path.param = d.parameter →
    AgreesAt s e h x ∧ ∀ base ks, h = .ref base ks →
      ∀ y : Path, y <+: e.path.below → y ≠ e.path.below → shapeAt x y = shapeAt (ownedAt s base) y

abbrev ObservationAgreement (row : List RowEntry) := CutsAgree (standardCuts row) row

/-- With no other declared writer the comparison reaches the root.
This does not claim that the effect row contains a whole read. -/
theorem ObservationAgreement.sole {row : List RowEntry} {r : String} {d : FormalReads}
    {base : Place} {ks : List Place}
    (agree : ObservationAgreement row s r d (.ref base ks) x)
    (tracked : Tracked row (fun _ => False) r d)
    (sole : ∀ f ∈ row, f.cat = .writes → f.path.param = d.parameter) :
    x = ownedAt s base := by
  let e : RowEntry := ⟨.reads, ⟨d.parameter, []⟩⟩
  have safe : ProtectedCut row e := fun f mem cat ne => absurd (sole f mem cat).symm ne
  have same := (agree tracked e safe rfl).1 [] base ⟨rfl, by simp [Place.below]⟩
  rw [bind_at_nil] at same
  exact same

variable {σ : StateSetting} {st T : State σ} {a b : ArrivalAt σ} {v out : SValuation}
  {α : Type} {body : Body α} {saved : Store} {act : ActId} {root : String}

/-- Transfer comparison through an edit without a WritesFilled premise. -/
theorem Edit.observations {cuts : CutFamily} {wk : WriteKind} (edit : Edit st T a b out wk root p c)
    (laws : StateLaws σ) (well : st.WellFormed = true) (rooted : st.formalsRooted = true)
    (cover : CoversUnder σ st a v) (keeps : KeepsInputs st v out)
    (separate : Separate st a) (rows : CutRows st a a.entry body act)
    (step : CutStep cuts body act st a b)
    (before : AtFormals st v (fun r d _ => CutsAgree cuts body.row a.store r d)) :
    AtFormals T out (fun r d _ => CutsAgree cuts body.row b.store r d) := by
  have memo := FollowsProof.evalAll_kept (Extend.wellFormed_iff.mp well) keeps
  have initial : AtFormals st out (fun r d _ => CutsAgree cuts body.row a.store r d) := by
    unfold AtFormals
    rw [memo]
    exact before
  obtain ⟨old, t, base, path, W⟩ := edit.wrote
  refine AtFormals.wrote initial well W edit.others ?_ ?_
  · intro d ty h prev next formal _ cap _ prop write tracked e mem name
    obtain ⟨z, place, agree⟩ := cover.2.2.2.1 (root, old) (mem_of_lookup _ W.rootVer)
    dsimp only at place agree
    have placeEq := Option.some.inj (place.symm.trans W.place)
    subst z
    unfold RootAgreement at agree
    rw [formal, ← memo] at agree
    obtain ⟨held, _, parts⟩ := Iterations.formalParts_of laws agree
    have heldEq := Option.some.inj (parts.capture.symm.trans cap)
    subst held
    have loc := (FollowsProof.lands_below formal W.lands cap parts.held).1
    obtain ⟨value, shapes⟩ := prop tracked e mem name
    refine ⟨value.own edit.put loc (written_put write) ?_, ?_⟩
    · intro b es ks eq
      have typed := parts.held
      rw [eq] at typed
      simp only [captureTyped, Bool.and_eq_true] at typed
      exact typed.1.1.2
    · intro z ks eq y pre ne
      subst h
      have atPlace : z.below path = p := Option.some.inj loc
      have put := edit.put
      rw [← atPlace] at put
      have store := written_put (store_written (r := z.root) (path := z.path) (q := path) put)
      rw [← ownedAt_eq, ← ownedAt_eq] at store
      exact paired_shape (written_put write) store (shapes z ks rfl y pre ne)
  · intro r d ty h x ne formal cap prop tracked e mem name
    obtain ⟨ver, _, _, found, _⟩ := before r d formal
    obtain ⟨value, shapes⟩ := prop tracked e mem name
    have held := captured laws cover formal found (parameter_root rooted formal found) (by rw [← memo]; exact cap)
    rcases step r d formal h held e mem name with clear | ⟨same, layout⟩
    case inr =>
      exact ⟨fun q z cut => (value q z cut).trans (same q z cut),
        fun z ks eq y pre diff => (shapes z ks eq y pre diff).trans (layout z ks eq y pre diff)⟩
    have off := fun {q z} (cut : CutPath e h q z) =>
      edit.separated_of laws well rooted cover keeps separate rows ne formal found cap name cut
        (fun f hf cat other => clear q z cut f hf cat other p)
    refine ⟨value.beside edit.put (fun _ _ cut => off cut), ?_⟩
    intro z ks eq y pre diff
    subst h
    have misses := off (q := e.path.below) (z := z.below e.path.below) ⟨rfl, rfl⟩
    have clear : p.covers (z.below y) = false := by
      refine Bool.eq_false_iff.mpr fun hit => Bool.eq_false_iff.mp (Bool.or_eq_false_iff.mp misses).1
        (ov_covers_trans hit (ov_covers_iff.mpr ⟨rfl, ?_⟩))
      exact (List.prefix_append_right_inj _).mpr pre
    rw [shapes z ks rfl y pre diff]
    unfold shapeAt
    rw [← ownedAt_suffix, ← ownedAt_suffix]
    exact (store_shape_off edit.put clear).symm

end Kernel.ReferentVersions
