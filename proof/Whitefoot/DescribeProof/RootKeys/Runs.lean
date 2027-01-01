module

public import Whitefoot.DescribeProof.HeldReferences.Runs
public import Whitefoot.DescribeProof.KnownReferents.Proved
public import Whitefoot.DescribeProof.RootKeys.AtRead

/-!
# Key sets through the execution of an activation (part L8)

The function of the current point supplies the source fixing relation.
At a step or return the point changes, and at settlement only the arrival
changes. The same induction thus covers a new iteration of a loop, a
waiting frame and a call completed in the current row.
-/

@[expose] public section


namespace Kernel.DescribeProof.RootKeys

open KnownReferents HeldReferences

variable {R : Reader} {src : SourceProgram} {G : SourceFn → KnownReferents.Fixes}

theorem Paths.runKeeps (D : Paths R src G) (covered : RunsCovered)
    (sound : DerivesSound (R.setting src) (R.derives src))
    (s : StrandId) (act : ActId) (ms : List (Machine SourcePt)) :
    RunKeeps R src s act ms (ByFunction R src G) where
  entry := fun _ _ _ into arrival _ => here_iff.mp (D.first into arrival)
  along := fun _ _ _ _ _ _ _ move _ ih => here_iff.mp (D.step (here_iff.mpr ih) move)
  returned := fun _ _ _ _ _ _ _ _ _ _ back _ ih => here_iff.mp (D.returned (here_iff.mpr ih) back)
  settles := fun _ _ _ _ trace settled _ took _ ih =>
    here_iff.mp (D.settled covered sound (here_iff.mpr ih) (traced_run trace) settled took)

/-- The function walks are the source part of #2193. They distinguish a
declaration of a fixed binding from any act that leaves its version alone. -/
theorem rootKeysKept_of_walks
    (walks : ∀ (R : Reader) (src : SourceProgram), R.Accepts src → R.Reads src → StateLaws (R.setting src) →
      ∀ f ∈ (R.source src).fns, FnWalks (sourceFixes (R.params src) (R.source src) (R.stateParams src) f)
        (R.params src) (R.stateParams src) (R.source src) f) : RootKeysKept := by
  intro covered _ _ _ _ _ R w permits src env start received h _ m prior _
  have D := source_paths h.accepts h.reads h.laws (walks R src h.accepts h.reads h.laws)
  exact D.keeps fun s act _ _ _ standing =>
    standing_keeps (D.runKeeps covered h.sound s act (m :: prior)) standing

/-- The source supplies the walks at both ordinary and post-call reads. -/
theorem rootKeysKept : RootKeysKept := rootKeysKept_of_walks source_walks

/-- A binding the source fixes the whole of a root for, or a place below it, holds a reference
with the key sets the root is reached under. The run alone shows this, so a use may ask it at
any cut of an edge. -/
theorem under_keys (covered : RunsCovered) (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) (sound : DerivesSound (R.setting src) (R.derives src))
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {frame : Frame SourcePt} {fn : SourceFn}
    (found : (R.source src).fn? frame.point.fn = some fn) {acts : List (Act (R.setting src))}
    {st : State (R.setting src)} {a : ArrivalAt (R.setting src)} {held : SValuation → Prop}
    (edge : _root_.Kernel.OnEdge R src m prior s frame acts st a held) {v : SValuation} (admit : held v)
    (cover : CoversUnder (R.setting src) st a v) {r root : String}
    (under : (sourceFixes (R.params src) (R.source src) (R.stateParams src) fn).Under r root) {place : Place} {h : Held}
    (there : a.place r = some place) (get : a.store.get? place = some h) (present : (st.rootVer r).isSome = true)
    (valid : formalValid st a root = true) : h.selectors = rootKeys st a root := by
  have D := source_paths accepts reads laws (source_walks R src accepts reads laws)
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some found
  have ident : (SPt.of frame.point).fn = fn.name := (RootTypes.named_fn found).symm
  obtain ⟨_, _, _, _, _, transfer, rfl, origin, ran⟩ := edge
  rw [List.append_assoc] at transfer
  have start := D.edge_start (fun _ standing =>
    here_iff.mpr (standing_keeps (D.runKeeps covered sound s _ (m :: prior)) standing)) origin hf ident
  exact D.binding start transfer rfl ran admit cover hf ident under there get present valid

end Kernel.DescribeProof.RootKeys
