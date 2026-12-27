import Whitefoot.DescribeProof.RootKeys.GuardKeys
import Whitefoot.DescribeProof.RootKeys.GuardTransfers

/-!
# From the version of the binding to the stored reference (part L8)
-/

namespace Kernel.DescribeProof.RootKeys

open KnownReferents StateProof

variable {R : Reader} {src : SourceProgram} {f : SourceFn} {r root : String}

/-- At either origin of an expression walk, a guard reads a newly
declared state or the ordinary reading names the root throughout the run. -/
theorem Paths.keysAt (D : Paths R src (sourceFixes (R.stateParams src)))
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
    (found : (R.source src).fn? frame.point.fn = some f)
    {tree : Tree} {rd : ActReads (R.setting src)} {fuel : Nat} {q : SPos} {w : Tree → Tree}
    (listed : (tree, rd, fuel, q, w) ∈ rowReads (R.params src) (R.stateParams src) (R.source src) f frame.point)
    (refers : rd.referent r = some root)
    {place : Place} {h : Held} (there : b.place r = some place) (get : b.store.get? place = some h)
    (present : ((st.applyAll pre).rootVer r).isSome = true) (valid : formalValid (st.applyAll pre) b root = true) :
    h.selectors = rootKeys (st.applyAll pre) b root := by
  have hf : f ∈ (R.source src).fns := List.mem_of_find?_eq_some found
  have fn : (SPt.of frame.point).fn = f.name := (RootTypes.named_fn found).symm
  have start := D.edge_start stands origin hf fn
  rcases reading listed refers with points | ⟨guard, rfl⟩
  · exact D.binding start mem eq taken admit cover hf fn points there get present valid
  obtain ⟨wf, g, _⟩ := start
  have binds := guard_transfer D.accepts D.reads found guard mem
  have formed := transfers_formed R src D.accepts D.reads _ _ _ mem
  have good := (D.listed mem hf fn).good D.laws (D.sound f hf) wf g formed
  obtain ⟨_, _, entry, _, placed, _⟩ := RootTypes.part_placed R src D.accepts D.reads D.laws hf
  have formal := known_param D.reads hf entry (RootTypes.entry_formed placed entry)
  obtain ⟨_, _, _, _, x, _, _, rfl⟩ := guard
  have plain : ∀ xs ys, acts = xs ++ ys →
      (st.applyAll xs).formal? (referentName (binderName x (frame.point.pos ++ [0]))) = none := by
    intro xs ys splitAt
    obtain ⟨wt, gt⟩ := good xs ys splitAt
    rw [formal_known wt, gt.known]
    cases lookup : (sourceFixes (R.stateParams src) f).known.lookup
        (referentName (binderName x (frame.point.pos ++ [0]))) with
    | none => rfl
    | some d => exact absurd rfl (state_apart D.reads hf formal x _ _ (mem_of_lookup _ lookup))
  have localName : (st.applyAll pre).formal? (binderName x (frame.point.pos ++ [0])) = none := by
    obtain ⟨wt, gt⟩ := good pre post eq
    rw [formal_known wt, gt.known]
    cases lookup : (sourceFixes (R.stateParams src) f).known.lookup (binderName x (frame.point.pos ++ [0])) with
    | none => rfl
    | some d => exact absurd (formal _ (mem_of_lookup _ lookup)).2 (RootTypes.binder_no_referent _ _ _)
  obtain ⟨z, hv⟩ := Option.isSome_iff_exists.1 present
  rw [plain_keys (plain pre post eq)]
  apply binds.noKeys D.laws wf plain eq formed taken z hv v admit h
  rw [stored_at cover localName hv, there]
  exact get

end Kernel.DescribeProof.RootKeys
