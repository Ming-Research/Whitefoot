module

public import Whitefoot.DescribeProof.ReferentVersions.Separation
public import Whitefoot.DescribeProof.ReferentVersions.Compared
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

open StateProof.FollowsProof

variable {x : Option Owned} {s : Store} {p : Place} {c : Option Held}

abbrev CutFamily := Held → RowEntry → Prop

def standardCuts (row : List RowEntry) : CutFamily := fun _ => ProtectedCut row

/-- Either every foreign write misses the selected path, or the two
stores agree there and at the nodes leading to it. -/
def CutStep {σ : StateSetting} {α : Type} (cuts : CutFamily) (body : Body α) (act : ActId)
    (st : State σ) (a b : ArrivalAt σ) : Prop :=
  ∀ r d, st.formal? r = some d → ∀ h, a.capture d = some h → ∀ e, cuts h e → e.path.param = d.parameter →
    (∀ q z, CutPath e h q z → ∀ f ∈ body.row, f.cat = .writes → e.path.param ≠ f.path.param →
      ∀ p, UnderEntry a.entry act f p → UnderEntry a.entry act e z → p.overlaps z = false) ∨
    ((∀ q z, CutPath e h q z → ownedAt a.store z = ownedAt b.store z) ∧
      ∀ base ks, h = .ref base ks → ∀ y : Path, y <+: e.path.below → y ≠ e.path.below →
        nodeAt (ownedAt a.store base) y = nodeAt (ownedAt b.store base) y)

theorem standard_step {σ : StateSetting} {α : Type} {body : Body α} {act : ActId}
    {st : State σ} {a b : ArrivalAt σ} (apart : ParameterWritesApart a.entry body act) :
    CutStep (standardCuts body.row) body act st a b := by
  intro r d formal h cap e safe name
  exact .inl fun _ z _ f hf cat ne p => apart f hf cat e (safe f hf cat ne) ne p z

/-- Keep agreement on read entries too, for the parameters tracked
by a write. Store the nodes above ordinary cuts separately. -/
def CutsAgree (cuts : CutFamily) (row : List RowEntry) (s : Store) (_ : String) (d : FormalReads)
    (h : Held) (x : Option Owned) : Prop :=
  WrittenByRow row d → ∀ e, cuts h e → e.path.param = d.parameter →
    AgreesAt s e h x ∧ ∀ base ks, h = .ref base ks →
      ∀ y : Path, y <+: e.path.below → y ≠ e.path.below → nodeAt x y = nodeAt (ownedAt s base) y

abbrev ObservationAgreement (row : List RowEntry) := CutsAgree (standardCuts row) row

/-- With no other declared writer the comparison reaches the root.
This does not claim that the effect row contains a whole read. -/
theorem ObservationAgreement.sole {row : List RowEntry} {r : String} {d : FormalReads}
    {base : Place} {ks : List Place}
    (agree : ObservationAgreement row s r d (.ref base ks) x)
    (tracked : WrittenByRow row d)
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
      exact paired_nodes (written_put write) store (shapes z ks rfl y pre ne)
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
    unfold nodeAt
    rw [← ownedAt_suffix, ← ownedAt_suffix]
    exact (node_put edit.put clear).symm

end Kernel.ReferentVersions
