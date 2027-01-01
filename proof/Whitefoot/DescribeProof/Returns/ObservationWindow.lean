module

public import Whitefoot.DescribeProof.Returns.ObservationOverlay
public import Whitefoot.DescribeProof.Returns.ObservationEntry
public import Whitefoot.DescribeProof.Returns.ObservationPaths

/-!
# The window of an auxiliary observation

Recover the address in the entry store. The observation may be of a
later value. Only the shapes at the parents of the window must persist.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.CallWrites StateProof.PlacesAgree

variable {σ : StateSetting} {T : Type} {tc : TypeCells T} {rt : Root → Option T}
  {s : Store} {p : Place} {b : T} {w W : Option Owned} {base : Path}
  {steps : List RowStep} {part : ObservedPart} {suffix : List (StepR T)}

/-- At each visited address that holds a value, entry typing supplies
the aggregate needed by a field step. -/
def FitsBelow (tc : TypeCells T) (s : Store) (rt : Root → Option T) (p : Place) : Prop :=
  ∀ c v a, p.covers c = true → RowEdit.addressTy tc s rt c = some v → ownedAt s c = some a →
    ∃ k, fitsF tc k v a [] = true

private theorem tag_kept {x y : Option Owned} {v : Nat}
    (same : x.map Owned.shape = y.map Owned.shape) (tag : x.bind Owned.tag? = some v) :
    y.bind Owned.tag? = some v := by
  obtain ⟨a, rfl, ha⟩ := Option.bind_eq_some_iff.mp tag
  obtain ⟨a, rfl, eq⟩ := Option.map_eq_some_iff.mp same.symm
  exact (shape_parts eq).1.trans ha

/-- The two sibling paths are known before recovering any address
types. The support path may continue beyond the first child. -/
theorem MeasureSupportAt.paths (support : MeasureSupportAt σ part base w steps) :
    ∃ pre i j rest, base ++ steps.map RowStep.part = pre ++ [i] ∧ part.path = pre ++ (j :: rest) ∧
      j ≠ Layout.slots ∧ j ≠ Layout.len ∧ j ≠ i := by
  induction support with
  | @measure pre a i j rest _ _ _ path slot len ne =>
    exact ⟨pre, i, j, rest, rfl, path, slot, len, ne⟩
  | field _ _ ih | payload _ _ ih =>
    simpa only [List.map_cons, RowStep.part, List.append_assoc, List.singleton_append] using ih

/-- Agreement at a sibling includes every layout word under it. -/
theorem ReadAlong.alike {x y : Option Owned} {q : Path}
    (agree : ReadAlong x y q) (under : q <+: part.path) : StateProof.CallWrites.Alike x y part := by
  have below : ∀ r : Path, q <+: r → x.bind (·.at? r) = y.bind (·.at? r) := by
    rintro _ ⟨tail, rfl⟩
    rw [at_append, at_append y, agree.1]
  have value := below _ under
  refine ⟨?_, fun _ _ => value, fun z _ _ => congrArg (fun a => lengthAdmits a z) value⟩
  intro r pre _
  rcases List.prefix_or_prefix_of_prefix pre under with above | deeper
  · exact agree.2 _ above
  · exact congrArg (Option.map Owned.shape) (below r deeper)

/-- The last step selects a word at a storage type. Neither a stale tag
nor a sibling of a different variant can establish the address. -/
theorem MeasureSupportAt.window (support : MeasureSupportAt σ part base w steps)
    (typed : RegionReads.PathTyped tc b (steps.map RowStep.toStepR ++ suffix))
    (present : W.bind (·.at? base) = w)
    (fit : FitsBelow tc s rt p) (addr : RowEdit.addressTy tc s rt (p.below base) = some b)
    (shapes : ∀ q : Path, q <+: base ++ steps.map RowStep.part → q ≠ base ++ steps.map RowStep.part →
      shapeAt W q = (ownedAt s (p.below q)).map Owned.shape) :
    ∃ pre i j rest t u, base ++ steps.map RowStep.part = pre ++ [i] ∧ part.path = pre ++ (j :: rest) ∧
      j ≠ Layout.slots ∧ j ≠ Layout.len ∧ j ≠ i ∧
      RowEdit.addressTy tc s rt (p.below pre) = some t ∧ tc.elem t = some u := by
  induction support generalizing b with
  | @measure pre a i j rest t m _ path slot len ne =>
    change RegionReads.PathTyped _ _ (.measure i :: suffix) at typed
    cases typed with
    | many _ _ _ impossible => cases impossible
    | measure _ _ elem => exact ⟨pre, i, j, rest, _, _, rfl, path, slot, len, ne, addr, elem⟩
  | @field pre x i tail exists_ _ ih =>
    change RegionReads.PathTyped tc b (.field i :: (tail.map RowStep.toStepR ++ suffix)) at typed
    generalize ht : tail.map (RowStep.toStepR (Ty := T)) ++ suffix = ts at typed
    cases typed with
    | many _ _ _ impossible => cases impossible
    | @field _ u _ _ plain elem variants field more =>
      subst ts
      have same := shapes pre ⟨_, rfl⟩ (by simp [RowStep.part])
      unfold shapeAt at same
      rw [present] at same
      obtain ⟨a, eq⟩ := Option.isSome_iff_exists.mp exists_
      rw [eq] at same
      obtain ⟨v, held, _⟩ := Option.map_eq_some_iff.mp same.symm
      obtain ⟨_, good⟩ := fit _ _ _ (ov_covers_below p pre) addr held
      have tagged := TypedPath.tagged_of_fit plain good
      have target : partTy tc b v i = some u := by
        cases v <;> try cases tagged
        simpa only [partTy, variants] using field
      have child := RowHeldFit.addressTy_below addr (RowHeldFit.route_field (held_of_owned held) plain elem target)
      rw [below_twice] at child
      have next := ih more (by rw [at_append, present]) child (by
        simpa only [List.map_cons, RowStep.part, List.append_assoc, List.singleton_append] using shapes)
      simpa only [List.map_cons, RowStep.part, List.append_assoc, List.singleton_append] using next
  | @payload pre x tag i tail active _ ih =>
    change RegionReads.PathTyped tc b (.payload tag i :: (tail.map RowStep.toStepR ++ suffix)) at typed
    generalize ht : tail.map (RowStep.toStepR (Ty := T)) ++ suffix = ts at typed
    cases typed with
    | many _ _ _ impossible => cases impossible
    | @payload _ u _ _ fs _ plain elem variant field more =>
      subst ts
      have same := shapes pre ⟨_, rfl⟩ (by simp [RowStep.part])
      unfold shapeAt at same
      rw [present] at same
      obtain ⟨v, held, tagged⟩ := Option.bind_eq_some_iff.mp (tag_kept same active)
      have target : partTy tc b v i = some u := by
        cases v <;> try cases tagged
        cases vs : tc.variants b with
        | nil => rw [vs] at variant; cases variant
        | cons =>
          rw [vs] at variant
          simp only [partTy, vs, variant, Option.getD_some]
          exact field
      have child := RowHeldFit.addressTy_below addr (RowHeldFit.route_field (held_of_owned held) plain elem target)
      rw [below_twice] at child
      have next := ih more (by rw [at_append, present]) child (by
        simpa only [List.map_cons, RowStep.part, List.append_assoc, List.singleton_append] using shapes)
      simpa only [List.map_cons, RowStep.part, List.append_assoc, List.singleton_append] using next

/-- A foreign entry meeting the auxiliary word and the measured
entry together protect every parent of both words. This requires no
assumption about the types or the tags at those parents. -/
theorem parent_spared {body : Body T} {act : ActId} {e f : RowEntry} {c q : Place} {i j : Nat}
    (apart : ParameterWritesApart s body act)
    (read : e ∈ body.row) (measured : UnderEntry s act e (c.below [i]))
    (write : f ∈ body.row) (other : e.path.param ≠ f.path.param)
    (foreign : UnderEntry s act f q) (hit : q.overlaps (c.below [j]) = true)
    {g : RowEntry} (member : g ∈ body.row) (writes : g.cat = .writes) (under : UnderEntry s act g p) :
    p.covers c = false := by
  refine Bool.eq_false_iff.mpr fun over => ?_
  by_cases same : e.path.param = g.path.param
  · have clear := apart g member writes f write (fun eq => other (same.trans eq.symm)) p q under foreign
    have miss := ov_apart_of_covers clear (ov_covers_trans over (ov_covers_below c [j])) (ov_covers_refl q)
    rw [Place.overlaps, Bool.or_comm] at miss
    exact Bool.false_ne_true (miss.symm.trans hit)
  · have clear := apart g member writes e read same p _ under measured
    have cover := ov_covers_trans over (ov_covers_below c [i])
    simp [Place.overlaps, cover] at clear

end Kernel.ReferentVersions

namespace Kernel.DescribeProof.Returns.ObservationCall

open StateProof StateProof.CallWrites ReferentVersions

variable {R : Reader} {src : SourceProgram} {w : Witness R} {permits : HostPermits}
  {env : Env} {start : EntryStart} {received : start.Formed} {m : Machine SourcePt}
  {prior : List (Machine SourcePt)} (b : ObservationCall R src m prior)

/-- Apply the trace comparison at the actual argument valuation.
Only a reached auxiliary word requires a comparison outside the cut. -/
theorem partial_of_support (h : DescribePremises w permits src env start received)
    (covered : RunsCovered) (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (frames : FramesAgree) (reach : ParametersReachStorage)
    {v : SValuation} (given : b.args v) (cover : CoversUnder (R.setting src) b.state b.a1 v)
    {a2 : ArrivalAt (R.setting src)}
    (before : ∀ g ∈ (R.source src).fns, (SPt.of b.g.point).fn = g.name →
      ∀ body, FnRow R w src g body → ∀ u, b.inputs u →
      CoversUnder (R.setting src) b.st (R.reading src b.made b.earlier b.s b.g) u →
      AtFormals b.st u (Observations body.row (R.reading src b.made b.earlier b.s b.g)))
    (aux : ∀ g ∈ (R.source src).fns, (SPt.of b.g.point).fn = g.name →
      ∀ body, FnRow R w src g body → ReferentVersions.RowStart (knownOf R src g) body b.g.readAct b.state b.a1 →
      RowsSelected (R.setting src) b.state body.row →
      ∀ r ver, (r, ver) ∈ b.state.roots → ∀ d, b.state.formal? r = some d →
      (∃ z, (r, z) ∈ callPlaces (R.setting src) b.state b.info v b.a1.store) →
      ∀ p base ks ty, Iterations.FormalParts b.state d (evalAll (R.setting src) v b.state) b.a1.entry b.a1.store
        r ver p (.ref base ks) ty →
      ∀ o e, DeclaredObservation R src body d ty o e →
      ∀ part, MeasureSupportAt (R.setting src) part [] (ownedAt a2.store base) e.path.steps →
      ∀ loc, physicalObservation (.ref base ks) part = some loc →
      (∀ q, (r, q) ∈ callPlaces (R.setting src) b.state b.info v b.a1.store → q.covers loc ≠ true) →
      ∀ pre i j rest, e.path.below = pre ++ [i] → part.path = pre ++ (j :: rest) →
      j ≠ Layout.slots → j ≠ Layout.len → j ≠ i →
      ReadAlong (contentValue (evalAll (R.setting src) v b.state) ver) (ownedAt b.a1.store base) (pre ++ [j]) ∧
      (contentValue (evalAll (R.setting src) v b.state) ver).all (·.unmapped part.path) =
        (ownedAt b.a1.store base).all (·.unmapped part.path)) :
    PartialObservations b.state v b.a1 a2 (callPlaces (R.setting src) b.state b.info v b.a1.store) := by
  obtain ⟨g, hg, name, body, row, S, selected, lift⟩ := b.observation_start h covered free so given
  have history := lift (before g hg name body row) cover
  refine b.partial_of_ordinary h covered free so frames reach given cover (g := g) S selected history ?_
  intro r ver mem d formal listed tracked other p base ks ty parts agree part seen loc physical missed
  rcases b.ordinary_observation h covered free so hg name row mem formal tracked other parts agree seen with
    same | ⟨o, e, decl, support⟩
  · exact same
  obtain ⟨pre, i, j, rest, cut, path, slot, len, ne⟩ := support.paths
  have along := aux g hg name body row S selected r ver mem d formal listed p base ks ty parts
    o e decl part support loc physical missed pre i j rest cut path slot len ne
  exact ⟨along.1.alike (by rw [path]; exact ⟨rest, by simp⟩), along.2⟩

end Kernel.DescribeProof.Returns.ObservationCall
