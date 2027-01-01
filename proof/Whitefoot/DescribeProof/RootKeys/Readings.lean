module

public import Whitefoot.DescribeProof.RootKeys.Steps
public import Whitefoot.DescribeProof.KnownReferents.Atomic
public import Whitefoot.RowActsStatements

/-!
# Which reading supplies a root (part L8)

Held moves change the names in scope, but keep the reading of a reference.
The only extra answer is for a guard at entry to an atomic statement. There
it names a freshly bound state, even if the body later rebinds its name.
-/

@[expose] public section


namespace Kernel.DescribeProof.RootKeys

open KnownReferents

variable {σ : StateSetting} {f : SourceFn} {pt : SourcePt} {r root : String}

def GuardBinding (f : SourceFn) (pt : SourcePt) (r : String) : Prop :=
  pt.phase = 0 ∧ ∃ s, stmtAt f.body pt.pos = some s ∧ s.stmt.prod = "atomic_stmt" ∧
    ∃ x t, (x, t) ∈ atomicTargets s.stmt ∧ r = binderName x (pt.pos ++ [0])

/-- What the block of an atomic statement binds first, its guard reads as declared there. -/
theorem guard_member {s : Tree} (hs : stmtAt f.body pt.pos = some s)
    (enabled : (pt.phase == 0 && s.stmt.prod == "atomic_stmt" && !(atomicTargets s.stmt).isEmpty) = true)
    (member : (boundIn s.stmt 0 (pt.pos ++ [0])).any (·.2 == r) = true) : GuardBinding f pt r := by
  obtain ⟨⟨phase, kind⟩, _⟩ := (by simpa only [Bool.and_eq_true] using enabled :
    ((pt.phase == 0) = true ∧ (s.stmt.prod == "atomic_stmt") = true) ∧
      (!(atomicTargets s.stmt).isEmpty) = true)
  have atomic := eq_of_beq kind
  refine ⟨eq_of_beq phase, s, hs, atomic, ?_⟩
  rw [RootTypes.bound_atomic atomic] at member
  obtain ⟨pair, mem, same⟩ := List.any_eq_true.1 member
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 mem
  have names : bindsIn s 0 = (atomicTargets s.stmt).map (·.1) := by
    unfold bindsIn
    dsimp only
    rw [atomic]
    rfl
  rw [names] at hx
  obtain ⟨⟨y, t⟩, target, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hx)
  exact ⟨y, t, target, (eq_of_beq same).symm⟩

theorem reading {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {tree : Tree}
    {rd : ActReads σ} {fuel : Nat} {q : SPos} {w : Tree → Tree}
    (listed : (tree, rd, fuel, q, w) ∈ rowReads prm sp src f pt) (refers : rd.referent r = some root) :
    Points f r root ∨ GuardBinding f pt r ∧ root = referentName r := by
  unfold rowReads at listed
  split at listed
  · cases listed
  · next s hs =>
    dsimp only at listed
    rcases List.mem_cons.1 listed with is | listed
    · cases is
      exact .inl ⟨pt.pos, refers⟩
    rcases List.mem_append.1 listed with listed | listed
    · obtain ⟨_, _, is⟩ := List.mem_map.1 listed
      cases is
      exact .inl ⟨pt.pos, refers⟩
    split at listed
    · next enabled =>
      cases List.mem_singleton.1 listed
      change (if (boundIn s.stmt 0 (pt.pos ++ [0])).any (·.2 == r) then some (referentName r)
        else referentAt f pt.pos r) = some root at refers
      split at refers
      · next member =>
        exact .inr ⟨guard_member hs enabled member, (Option.some.inj refers).symm⟩
      · exact .inl ⟨pt.pos, refers⟩
    · cases listed

variable {R : Reader} {src : SourceProgram}

/-- Use the source fixing relation of the function at this program point.
The code walks are supplied by the proof of known referents. -/
theorem source_paths (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (walks : ∀ f ∈ (R.source src).fns, FnWalks (sourceFixes (R.params src) (R.source src) (R.stateParams src) f)
      (R.params src) (R.stateParams src) (R.source src) f) :
    Paths R src (sourceFixes (R.params src) (R.source src) (R.stateParams src)) :=
  ⟨accepts, reads, laws, source_sound accepts reads laws, walks⟩

end Kernel.DescribeProof.RootKeys
