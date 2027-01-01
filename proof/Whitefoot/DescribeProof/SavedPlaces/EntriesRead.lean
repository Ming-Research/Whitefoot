module

public import Whitefoot.DescribeProof.ClauseReads.SharedChoice
public import Whitefoot.DescribeProof.HeldReferences.RunChoice
public import Whitefoot.DescribeProof.SavedPlaces.EntriesOrigin
public import Whitefoot.DescribeProof.SavedPlaces.LocatedSelection

/-! # The actual argument read after an entry selection [PRE-1, REF-1] -/

@[expose] public section

namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.Growing StateProof.Extend HeldReferences

variable {σ : StateSetting} {S : State σ} {v w : SValuation} {a b : ArrivalAt σ}

/-- A new entries node reads its captured range. Its choice follows
the map target before and after the act supplies the new nodes. -/
theorem entries_located (laws : StateLaws σ) (wf : S.WellFormed = true)
    {name len map set : String} {ty : σ.Ty} {e : Term} {t : RefTarget}
    (formed : (Act.entries name len map set ty e : Act σ).formedIn S = true)
    (taken : ActTaken σ S v a b (.entries name len map set ty e))
    (output : ActOutput S (.entries name len map set ty e) v w)
    (cover : CoversUnder σ S a v)
    (after : CoversUnder σ (S.perform (.entries name len map set ty e)) b w)
    (one : (S.targetsOf S.nodes.length map).filter (RefTarget.selected v (evalAll σ v S)) = [t])
    (named : ∀ p ms, contentIn (evalAll σ v S) (S.canon map) = some (.ref p ms) →
      NamedReference S v a (S.canon map) t.root (.ref p ms) (S.locationsOf t (S.canon map)))
    (formal : let T := S.perform (.entries name len map set ty e)
              ∀ target p el ev, SelectionOrigin T w b name target p el ev →
                ∀ d, T.formal? target.root = some d → FormalSelection T w b target p ev d) :
    let T := S.perform (.entries name len map set ty e)
    ∃ target g, (T.targetsOf T.nodes.length name).filter (RefTarget.selected w (evalAll σ w T)) = [target] ∧
      v.own name = some g ∧ LocatedSelection T w b name target g := by
  have same : b = a := taken.1
  subst b
  let T := S.perform (.entries name len map set ty e)
  let ts := (S.targetsOf S.nodes.length map).filterMap (S.entriesTarget (S.canon map) (S.canon set))
  have member : t ∈ S.targetsOf S.nodes.length map :=
    (List.mem_filter.1 (show t ∈ (S.targetsOf S.nodes.length map).filter
      (RefTarget.selected v (evalAll σ v S)) by rw [one]; exact List.mem_cons_self)).1
  obtain ⟨target, ev, p, keys, selectors, el, view, made, own, ref, entry, elem, origin⟩ :=
    entries_origin laws wf formed taken output (after.2.1.trans cover.2.1.symm) member named
  obtain ⟨quiet, well⟩ := perform_quiet laws (wellFormed_iff.1 wf) _ formed rfl
  have wt : T.WellFormed = true := well.wellFormed
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨fresh, _⟩, ne⟩, isMap⟩, isSet⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := formed
  have node : T.node? name = some ⟨name, .val (.ref ts), ty⟩ :=
    RootTypes.node_formed (fresh_name fresh) (bne_iff_ne.1 ne) _ _ _ _ _ _ _ _
  have listed := (node?_mem node).1
  have ok : ∀ u ∈ ts, TargetOk S u := entriesTarget_ok (wellFormed_iff.1 wf) isMap isSet
  have chosen : ts.filter (RefTarget.selected v (evalAll σ v S)) = [target] := by
    have changed : ∀ u ∈ S.targetsOf S.nodes.length map, ∀ y,
        S.entriesTarget (S.canon map) (S.canon set) u = some y →
        y.selected v (evalAll σ v S) = u.selected v (evalAll σ v S) := by
      intro u _ y eq
      unfold State.entriesTarget at eq
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 eq
      rfl
    unfold ts
    rw [filter_changed changed, one, List.filterMap_cons_some made]
    rfl
  have keep : ∀ u, KeepsInputs S v u → u.took = v.took →
      ts.filter (RefTarget.selected u (evalAll σ u T)) = [target] := by
    intro u keeps took
    exact (List.filter_congr fun y hy => ClauseReads.selected_alike wf wf wt (fun _ h => h)
      quiet.adds.nodes keeps took (ok y hy)).trans chosen
  obtain ⟨g, read⟩ := Option.isSome_iff_exists.1 (taken.2.1 _ listed (fresh_name fresh).new).1
  have value := val_content wt listed rfl read
  have head : ts.find? (RefTarget.selected v (evalAll σ v T)) = some target := by
    rw [← List.head?_filter, keep v (fun _ _ => rfl) rfl]
    rfl
  unfold nodeContent at value
  dsimp only at value
  rw [head] at value
  have run : target.capture.isRun = true := by
    unfold State.entriesTarget at made
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 made
    rfl
  have eq := given_run run own value
  subst g
  have isVal : T.isVal name = true := isVal_iff.2 ⟨_, _, node, rfl⟩
  refine ⟨target, _, ?_, own, (output.2 name isVal).symm.trans read, p, keys, selectors, el, view,
    rfl, ref, entry, elem, origin.atVersion laws wt after (formal target p el ev origin)⟩
  rw [ReadKey.targetsOf_node wt listed]
  exact keep w output.1 (after.1.trans cover.1.symm)

/-- Resolve a passed selection using the unique target and version
requested by the call, with the same valuation as the argument read. -/
theorem located_argument (laws : StateLaws σ) (wf : S.WellFormed = true)
    (cover : CoversUnder σ S a v) {r ver : String} {target t : RefTarget} {g : Held}
    (n : LocatedSelection S v a (S.canon r) target g)
    (chosen : (S.targetsOf S.nodes.length (S.canon r)).filter (RefTarget.selected v (evalAll σ v S)) = [target])
    (one : (S.targetsOf S.nodes.length (S.canon r)).filter (RefTarget.selected v (evalAll σ v S)) = [t])
    (version : S.rootVer t.root = some ver) :
    Returns.SourceWithin S v (S.writeSource (S.locationsOf t) t.root (S.canon r)) ver := by
  obtain rfl := List.singleton_inj.1 (chosen.symm.trans one)
  exact (n.argument laws cover version).within laws wf

end Kernel.DescribeProof.SavedPlaces
