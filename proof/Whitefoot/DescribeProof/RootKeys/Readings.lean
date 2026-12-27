import Whitefoot.DescribeProof.RootKeys.Steps
import Whitefoot.DescribeProof.KnownReferents.Atomic
import Whitefoot.RowActsStatements

/-!
# Which reading supplies a root (part L8)

Held moves change the names in scope, but keep the reading of a reference.
The only extra answer is for a guard at entry to an atomic statement. There
it names a freshly bound state, even if the body later rebinds its name.
-/

namespace Kernel.DescribeProof.RootKeys

open KnownReferents

variable {σ : StateSetting} {f : SourceFn} {pt : SourcePt} {r root : String}

def GuardBinding (f : SourceFn) (pt : SourcePt) (r : String) : Prop :=
  pt.phase = 0 ∧ ∃ s, stmtAt f.body pt.pos = some s ∧ s.stmt.prod = "atomic_stmt" ∧
    ∃ x t, (x, t) ∈ atomicTargets s.stmt ∧ r = binderName x (pt.pos ++ [0])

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
      obtain ⟨⟨phase, kind⟩, _⟩ := (by simpa only [Bool.and_eq_true] using enabled :
        ((pt.phase == 0) = true ∧ (s.stmt.prod == "atomic_stmt") = true) ∧
          (!(atomicTargets s.stmt).isEmpty) = true)
      have atomic := eq_of_beq kind
      change (if (boundIn s.stmt 0 (pt.pos ++ [0])).any (·.2 == r) then some (referentName r)
        else referentAt f pt.pos r) = some root at refers
      split at refers
      · next member =>
        refine .inr ⟨⟨eq_of_beq phase, s, hs, atomic, ?_⟩, (Option.some.inj refers).symm⟩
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
      · exact .inl ⟨pt.pos, refers⟩
    · cases listed

variable {R : Reader} {src : SourceProgram}

/-- Use the source fixing relation of the function at this program point.
The code walks are supplied by the proof of known referents. -/
theorem source_paths (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (walks : ∀ f ∈ (R.source src).fns, FnWalks (sourceFixes (R.stateParams src) f)
      (R.params src) (R.stateParams src) (R.source src) f) :
    Paths R src (sourceFixes (R.stateParams src)) :=
  ⟨accepts, reads, laws, source_sound accepts reads laws, walks⟩

/-- At either origin of an expression walk, the ordinary reading looks
up the same source binding as the invariant indexed by the point. -/
theorem Paths.ordinary (D : Paths R src (sourceFixes (R.stateParams src)))
    {m : Machine SourcePt} {ms : List (Machine SourcePt)} {s : StrandId} {frame : Frame SourcePt}
    {st : State (R.setting src)} {a b : ArrivalAt (R.setting src)} {prior out : SValuation → Prop}
    {acts pre post : List (Act (R.setting src))}
    (stands : ∀ inputs, R.Standing src m ms s frame.readAct (SPt.of frame.point)
      (R.reading src m ms s frame) inputs →
      Here R src (sourceFixes (R.stateParams src)) (SPt.of frame.point) (R.reading src m ms s frame) inputs)
    (origin : EdgeFrom R src m ms s frame st a prior)
    (mem : (SPt.of frame.point, some st, acts) ∈ (R.symbolic src).transfers (R.derives src))
    (eq : acts = pre ++ post) (taken : ActsTaken (R.setting src) st pre a b prior out)
    {v : SValuation} (admit : out v) (cover : CoversUnder (R.setting src) (st.applyAll pre) b v)
    (found : (R.source src).fn? frame.point.fn = some f) (points : Points f r root)
    {place : Place} {h : Held} (there : b.place r = some place) (get : b.store.get? place = some h)
    (present : ((st.applyAll pre).rootVer r).isSome = true) (valid : formalValid (st.applyAll pre) b root = true) :
    h.selectors = rootKeys (st.applyAll pre) b root := by
  have hf : f ∈ (R.source src).fns := List.mem_of_find?_eq_some found
  have fn : (SPt.of frame.point).fn = f.name := (RootTypes.named_fn found).symm
  exact D.binding (D.edge_start stands origin hf fn) mem eq taken admit cover hf fn points there get present valid

end Kernel.DescribeProof.RootKeys
