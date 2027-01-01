module

public import Whitefoot.DescribeProof.Returns.ObservationPhysical

/-!
# Auxiliary cuts in the symbolic comparison

The family is fixed by the entry store. A path may be separated at
the actual selection even though the declaration lists only its
sibling. If another parameter can write there, compare the two
physical stores via the common entry instead.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.PlacesAgree DescribeProof

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
  {env : Env} {start : EntryStart} {received : start.Formed} {g : SourceFn} {body : Body R.BodyTy}
  {id : ActId} {a b : ArrivalAt (R.setting src)} {st : State (R.setting src)}
  {p : SPt} {entry : Store}

def auxiliaryCuts {T : Type} (tc : TypeCells T) (body : Body T) (id : ActId) (entry : Store) :
    CutFamily := fun h e =>
  ProtectedCut body.row e ∨
  (∀ q z, CutPath e h q z → ∀ f ∈ body.row, f.cat = .writes → e.path.param ≠ f.path.param →
    ∀ y, UnderEntry entry id f y → y.overlaps z = false) ∨
  ∃ base ks pre j, h = .ref base ks ∧ e.path.below = pre ++ [j] ∧
    Nonempty (SupportSite tc entry id body base (base.below pre) j)

theorem auxiliary_step (S : RowStart (knownOf R src g) body id st a)
    (before : Physical R src g body id a) (after : Physical R src g body id b)
    (first : a.entry = entry) (last : b.entry = a.entry) :
    CutStep (auxiliaryCuts (R.cells src) body id entry) body id st a b := by
  subst entry
  intro r d formal h cap e safe name
  rcases safe with ordinary | clear | ⟨base, ks, pre, j, rfl, path, ⟨site⟩⟩
  · exact standard_step S.apart r d formal h cap e ordinary name
  · exact .inl fun q z cut f hf cat diff y under _ => clear q z cut f hf cat diff y under
  have known := S.formal formal
  have saved := (S.saved r d known).trans cap
  have safe := site.safe
  unfold Physical at after
  rw [last] at after
  obtain ⟨parents, value⟩ := before r d known base ks saved _ site.below safe
  obtain ⟨parents', value'⟩ := after r d known base ks saved _ site.below safe
  right
  constructor
  · intro q z cut
    obtain ⟨rfl, rfl⟩ := cut
    rw [path, ← below_twice]
    exact (value j site).trans (value' j site).symm
  · intro y keys eq u le ne
    obtain ⟨eqBase, eqKeys⟩ := Held.ref.inj eq
    subst y keys
    rw [path] at le ne
    have under : u <+: pre := List.prefix_of_prefix_length_le le (List.prefix_append _ _) (by
      have lt := Nat.lt_of_le_of_ne le.length_le (fun eq => ne (le.eq_of_length eq))
      simp only [List.length_append, List.length_singleton] at lt
      omega)
    have over : (base.below u).covers (base.below pre) = true :=
      ov_covers_iff.mpr ⟨rfl, (List.prefix_append_right_inj _).mpr under⟩
    have same := (parents r d known base ks saved _ (ov_covers_below base u) over).trans
      (parents' r d known base ks saved _ (ov_covers_below base u) over).symm
    unfold StateProof.FollowsProof.nodeAt
    rw [← ownedAt_suffix, ← ownedAt_suffix]
    exact same

abbrev Auxiliary (R : Reader) (src : SourceProgram) (body : Body R.BodyTy) (id : ActId)
    (entry : Store) (a : ArrivalAt (R.setting src)) :=
  Observing (auxiliaryCuts (R.cells src) body id entry) body.row a

theorem auxiliary_standard {v : SValuation}
    (obs : AtFormals st v (Auxiliary R src body id entry a)) :
    AtFormals st v (Observations body.row a) := by
  intro r d formal
  obtain ⟨ver, ty, held, root, typed, cap, value⟩ := obs r d formal
  exact ⟨ver, ty, held, root, typed, cap, fun tracked e safe => value tracked e (.inl safe)⟩

theorem auxiliary_prefix {acts rest : List (Act (R.setting src))} {prior out : SValuation → Prop}
    (h : DescribePremises w permits src env start received)
    (row : FnRow R w src g body) (S : RowStart (knownOf R src g) body id st a)
    (types : EntryTypes (R.cells src) a.entry body id) (first : a.entry = entry)
    (hg : g ∈ (R.source src).fns) (name : p.fn = g.name)
    (listed : (p, some st, acts ++ rest) ∈ (R.symbolic src).transfers (R.derives src))
    (taken : ActsTaken (R.setting src) st acts a b prior out)
    (physical : ∀ v, prior v → CoversUnder (R.setting src) st a v → Physical R src g body id a)
    (initial : ∀ v, prior v → CoversUnder (R.setting src) st a v → AtFormals st v (Auxiliary R src body id entry a)) :
    ∀ v, out v → CoversUnder (R.setting src) (st.applyAll acts) b v →
      AtFormals (st.applyAll acts) v (Auxiliary R src body id entry b) := by
  refine observing_prefix h row S hg name listed taken ?_ initial
  intro pre act post eq change c d inputs earlier x batch given fresh cover y one output after
  rw [eq, List.append_assoc, List.cons_append] at listed
  have raw : CoversUnder (R.setting src) (st.applyAll pre) c x :=
    FollowsProof.coversUnder_same (evalAll_supply x _ batch fresh).symm rfl rfl cover
  have old := physical_prefix h row S types hg name listed earlier physical x given raw
  have formed := transfers_formed R src h.accepts h.reads _ _ _ listed
  rw [FormsProof.actsFormed_append, Bool.and_eq_true] at formed
  have ready := (Bool.and_eq_true_iff.mp (show (act.formedIn (st.applyAll pre) &&
    ((st.applyAll pre).perform act).actsFormed (post ++ rest)) = true from formed.2)).1
  have here := S.acts h.laws formed.1 (known_along h hg listed name).2 earlier ⟨x, given⟩
  have eqEntry := (unplaced_kept earlier ⟨x, given⟩).2.1
  rw [← eqEntry] at types
  have new := physical_change h row hg name listed here types old ready change cover one output after
  exact auxiliary_step here old new (eqEntry.trans first) (FormsProof.act_keeps one).1

end Kernel.ReferentVersions
