import Whitefoot.DescribeProof.Returns.BeforeCall
import Whitefoot.DescribeProof.Returns.ObservationArguments

/-!
# Shapes supplied by a listed write

Membership rules out failed resolution for this entry alone. In a range
the first step is the original element ordinal, so every listed write
compares the shape of the projection at the empty path.
-/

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

/-- An observation above a listed write sees an aggregate where the
old length lookup cannot admit an index. -/
theorem alike_above_write {x y : Owned} {q : Path} {part : ObservedPart}
    (taken : StateProof.CallWrites.Takes x y q) (above : part.path <+: q) (strict : part.path ≠ q)
    (support : part.prefixOnly = true ∨ part.lookup.isSome = true) :
    StateProof.CallWrites.Alike (some x) (some y) part := by
  refine ⟨fun u pre _ => (taken.above u (pre.trans above)
    (fun eq => strict (prefix_antisymm above (eq ▸ pre)))).1, ?_, ?_⟩
  · intro look plain
    simp [look, plain] at support
  · intro i _ _
    obtain ⟨same, agg⟩ := taken.above _ above strict
    have other : (shapeAt (some y) part.path).join.isSome = true := same ▸ agg
    exact (admits_shape agg i).trans (admits_shape other i).symm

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
    StateProof.CallWrites.Alike x (captureContents s (.range base es ks)) part := by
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
    have value := (agree (tracked_row member cat param) e (fun _ _ _ _ => member) param).1
    refine value.alike cut ?_ (by rw [atPath]; exact ⟨tail, rfl⟩)
    intro u pre ne
    have zero : u = [] := by
      have lt : u.length < [i].length := Nat.lt_of_le_of_ne pre.length_le (fun eq => ne (pre.eq_of_length eq))
      exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt))
    have nonempty : [] ≠ q := by rintro rfl; cases path
    rw [zero, version, stored]
    exact (taken.above [] List.nil_prefix nonempty).1

end Kernel.DescribeProof.Returns
