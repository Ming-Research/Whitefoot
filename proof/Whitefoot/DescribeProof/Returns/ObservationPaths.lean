module

public import Whitefoot.DescribeProof.Returns.BeforeCall
public import Whitefoot.DescribeProof.Returns.ObservationArguments

/-!
# Shapes supplied by a listed write

Membership rules out failed resolution for this entry alone. In a range
the first step is the original element ordinal, so every listed write
compares the shape of the projection at the empty path.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open StateProof StateProof.CallWrites StateProof.Iterations RootsMade ReferentVersions

variable {σ : StateSetting} {st : State σ} {v : SValuation} {a : ArrivalAt σ}
  {r ver : String} {p z : Place} {c : Held} {ty : σ.Ty} {d : FormalReads} {info : CallInfo σ}

/-- A listed place supplies a path in both old contents. -/
theorem listed_takes (laws : StateLaws σ) (one : OneEach st) (rooted : st.formalsRooted = true)
    (cover : CoversUnder σ st a v) (mem : (r, ver) ∈ st.roots) (formal : st.formal? r = some d)
    (parts : FormalParts st d (evalAll σ v st) a.entry a.store r ver p c ty)
    (listed : (r, z) ∈ callPlaces σ st info v a.store) :
    ∃ q x y, placeOf c q = some z ∧ contentValue (evalAll σ v st) ver = some x ∧
      captureContents a.store c = some y ∧ StateProof.CallWrites.Takes x y q := by
  have cap := (formal_frame cover rooted mem formal parts).1
  have same : a.sameBut a := ⟨rfl, rfl, rfl, fun _ _ _ _ => rfl⟩
  obtain ⟨held, captured, picks⟩ := root_capture laws cover rooted same mem
  have eq := Option.some.inj ((picks d formal).symm.trans cap)
  subst held
  have root := one.listed_ver mem
  obtain ⟨e, _, t, _, rfl, among⟩ := mem_callPlaces.mp listed
  cases found : rowPlaces σ st v a.store e.1 t e.2 with
  | none => rw [found] at among; cases among
  | some ps =>
    rw [found] at among
    obtain ⟨_, _, x, y, _, _, _, version, stored, _, _, each⟩ := rowPlaces_spec found
    obtain ⟨q, path, alike⟩ := each z among
    rw [root, Option.bind_some] at version
    exact ⟨q, x, y, captured.path _ _ _ path, version, captured.stored _ _ _ stored, takes_of_alike alike⟩

/-- An observation above a listed write sees a parent where the
old length lookup cannot admit an index. -/
theorem alike_above_write {x y : Owned} {q : Path} {part : ObservedPart}
    (taken : StateProof.CallWrites.Takes x y q) (above : part.path <+: q) (strict : part.path ≠ q)
    (support : part.prefixOnly = true ∨ part.lookup.isSome = true) :
    StateProof.CallWrites.Alike (some x) (some y) part := by
  refine ⟨fun u pre _ => shapeAt_of_parents (taken.above u (pre.trans above)
    (fun eq => strict (prefix_antisymm above (eq ▸ pre)))).1, ?_, ?_⟩
  · intro look plain
    simp [look, plain] at support
  · intro i _ _
    obtain ⟨same, agg⟩ := taken.above _ above strict
    have other : (writeShapeAt (some y) part.path).join.isSome = true := same ▸ agg
    exact (admits_parent agg i).trans (admits_parent other i).symm

/-- A written projection has a row entry selecting every original
element. Compare the returned part at its original ordinal. -/
theorem projected_alike {row : List RowEntry} {s saved : Store} {act : ActId}
    {base : RunBase} {es ks : List Place} {x : Option Owned} {e : RowEntry}
    (agree : ObservationAgreement row s r d (.range base es ks) x)
    (member : e ∈ row) (cat : e.cat = .writes) (param : e.path.param = d.parameter)
    (held : saved.root? (.binding act (entryName d.parameter)) = some (.range base es ks))
    (under : UnderEntry saved act e z)
    {q : Path} {w y : Owned} (path : placeOf (.range base es ks) q = some z)
    (version : x = some w) (stored : captureContents s (.range base es ks) = some y) (taken : StateProof.CallWrites.Takes w y q)
    {part : ObservedPart} {loc : Place} (physical : physicalObservation (.range base es ks) part = some loc) :
    StateProof.CallWrites.Alike x (captureContents s (.range base es ks)) part ∧
      x.all (·.unmapped part.path) = (captureContents s (.range base es ks)).all (·.unmapped part.path) := by
  obtain ⟨_, mem, _⟩ := under
  rw [param, held, heldRowPlaces_range] at mem
  have empty : e.path.steps = [] := by
    cases steps : e.path.steps with
    | nil => rfl
    | cons => simp [steps] at mem
  rw [physical_placeOf] at physical
  cases atPath : part.path with
  | nil => rw [atPath] at physical; cases physical
  | cons i tail =>
    rw [atPath] at physical
    obtain ⟨slot, found, _⟩ := Option.map_eq_some_iff.mp physical
    have cut : CutPath e (.range base es ks) [i] slot := ⟨empty, i, rfl, found⟩
    have value := (agree ⟨e, member, cat, param⟩ e (fun _ _ _ _ => member) param).1
    have nonempty : [] ≠ q := by rintro rfl; cases path
    have shape := shapeAt_of_parents (taken.above [] List.nil_prefix nonempty).1
    have below : [i] <+: part.path := by rw [atPath]; exact ⟨tail, rfl⟩
    refine ⟨value.alike cut ?_ below, ?_⟩
    · intro u pre ne
      have zero : u = [] := by
        have lt : u.length < [i].length := Nat.lt_of_le_of_ne pre.length_le (fun eq => ne (pre.eq_of_length eq))
        exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt))
      rw [zero, version, stored]
      exact shape
    · have same := value.below cut (List.prefix_refl _)
      rw [version, stored] at same ⊢
      rw [shapeAt_nil, shapeAt_nil, Option.map_some, Option.map_some] at shape
      have agg : w.shape.isSome = true := by
        rw [Option.some.inj shape, ← show projectRange s es = y from Option.some.inj stored]
        rfl
      exact unmapped_projected (Option.some.inj shape) agg same ⟨tail, rfl⟩

end Kernel.DescribeProof.Returns

namespace Kernel.DescribeProof.Returns.ObservationCall

open StateProof StateProof.CallWrites StateProof.Iterations ReferentVersions

/-- After transporting agreement through the arguments, only ordinary
captures with another declared writer need the static read comparison.
The witness for a projection is the individual listed write itself. -/
theorem partial_of_ordinary {R : Reader} {src : SourceProgram} {w : Witness R} {permits : HostPermits}
    {env : Env} {start : EntryStart} {received : start.Formed} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} (b : ObservationCall R src m prior)
    (h : DescribePremises w permits src env start received)
    (covered : RunsCovered) (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (frames : FramesAgree) (reach : ParametersReachStorage)
    {v : SValuation} (given : b.args v) (cover : CoversUnder (R.setting src) b.state b.a1 v)
    {g : SourceFn} {body : Body R.BodyTy}
    (S : ReferentVersions.RowStart (knownOf R src g) body b.g.readAct b.state b.a1)
    (selected : RowsSelected (R.setting src) b.state body.row)
    (history : AtFormals b.state v (Observations body.row b.a1))
    {a2 : ArrivalAt (R.setting src)}
    (ordinary : ∀ r ver, (r, ver) ∈ b.state.roots → ∀ d, b.state.formal? r = some d →
      (∃ z, (r, z) ∈ callPlaces (R.setting src) b.state b.info v b.a1.store) →
      WrittenByRow body.row d →
      (∃ f ∈ body.row, f.cat = .writes ∧ f.path.param ≠ d.parameter) →
      ∀ p base ks ty, FormalParts b.state d (evalAll (R.setting src) v b.state) b.a1.entry b.a1.store
        r ver p (.ref base ks) ty →
      ObservationAgreement body.row b.a1.store r d (.ref base ks) (contentValue (evalAll (R.setting src) v b.state) ver) →
      ∀ part ∈ observed b.state d (evalAll (R.setting src) v b.state) b.a1.entry ty (ownedAt a2.store base),
        ∀ loc, physicalObservation (.ref base ks) part = some loc →
        (∀ q, (r, q) ∈ callPlaces (R.setting src) b.state b.info v b.a1.store → q.covers loc ≠ true) →
        StateProof.CallWrites.Alike (contentValue (evalAll (R.setting src) v b.state) ver) (ownedAt b.a1.store base) part ∧
        (contentValue (evalAll (R.setting src) v b.state) ver).all (·.unmapped part.path) =
          (ownedAt b.a1.store base).all (·.unmapped part.path)) :
    PartialObservations b.state v b.a1 a2 (callPlaces (R.setting src) b.state b.info v b.a1.store) := by
  rintro r ver mem d formal ⟨z, listed⟩ p c ty parts different _ part seen loc physical missed
  obtain ⟨one, rooted⟩ := b.observation_roots h
  obtain ⟨e, member, cat, param, under⟩ := b.observation_writer h covered free so frames reach given cover
    (g := g) S selected listed formal
  obtain ⟨ver', _, held, root, _, captured, agree⟩ := history r d formal
  have same := Option.some.inj (root.symm.trans (one.listed_ver mem))
  have eq := Option.some.inj (captured.symm.trans parts.capture)
  subst ver' held
  change ObservationAgreement body.row b.a1.store r d c _ at agree
  cases c with
  | owned => exact False.elim (Bool.false_ne_true parts.held)
  | range base es ks =>
    obtain ⟨q, x, y, path, version, stored, taken⟩ := listed_takes h.laws one rooted cover mem formal parts listed
    have saved := (S.saved _ _ (S.formal formal)).trans (formal_frame cover rooted mem formal parts).1
    exact projected_alike agree member cat param saved under path version stored taken physical
  | ref base ks =>
    have tracked : WrittenByRow body.row d := ⟨e, member, cat, param⟩
    refine ordinary r ver mem d formal ⟨z, listed⟩ tracked ?_ p base ks ty parts agree part seen loc physical missed
    apply Classical.byContradiction
    intro absent
    exact different (agree.sole tracked fun f hf write => Classical.byContradiction fun ne =>
      absent ⟨f, hf, write, ne⟩)

end Kernel.DescribeProof.Returns.ObservationCall
