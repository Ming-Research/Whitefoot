import Whitefoot.StateProof.Bounds.Places
import Whitefoot.StateProof.Header.Iterations
import Whitefoot.StateProof.Header.Written

/-!
# What the version check gives at a loop's back edge (STATE-5)

The check starts with the version on entering the loop. Each node it adds
gives the type of that version and a description of what may differ from
it. `listed_induction` reads those descriptions in the input's valuation.
The root need not be a parameter, or have any written place.
-/

namespace Kernel
namespace StateProof
namespace HeaderPlaces

open Growing Iterations

variable {σ : StateSetting}

/-- What the formation check supplies for one root that the header takes
from the entering state in whole or in part. -/
theorem backedge_listed {entering input : State σ} {nexts : List (State σ)} {h : HeaderInfo}
    (kept : h.keptByNexts entering nexts = true) (next : input ∈ nexts)
    {r old now : String} (part : h.takesPart r = true)
    (first : entering.rootVer r = some old) (last : input.rootVer r = some now) :
    (h.placesOf r).any ChangedPlace.everyValue = false ∧
    ((h.placesOf r).isEmpty = false → ∀ d, entering.formal? r = some d → d.rows ≠ []) ∧
    (entering.listedVersions input r old (h.placesOf r)).lookup now = some .listed := by
  have empty := (Bool.and_eq_true_iff.1
    (List.all_eq_true.1 (Bool.and_eq_true_iff.1 kept).2 _ next)).2
  have out : r ∉ h.unlisted entering input := by rw [List.isEmpty_iff.1 empty]; simp
  have no : ((h.placesOf r).any ChangedPlace.everyValue ||
      !(h.placesOf r).isEmpty && (entering.formal? r).any (·.rows.isEmpty) ||
      (entering.listedVersions input r old (h.placesOf r)).lookup now != some .listed) = false := by
    apply Bool.eq_false_iff.2
    intro bad
    apply out
    refine List.mem_map.2 ⟨(r, old), List.mem_filter.2 ⟨mem_of_lookup _ first, ?_⟩, rfl⟩
    dsimp only
    rw [part, last]
    exact bad
  simp only [Bool.or_eq_false_iff] at no
  refine ⟨no.1.1, fun nonempty d formal nil => ?_, ?_⟩
  · have impossible := no.1.2
    simp [nonempty, formal, nil] at impossible
  · exact Classical.byContradiction fun ne => Bool.eq_false_iff.1 no.2 (bne_iff_ne.2 ne)

/-- The nodes of the entering state are also nodes of this input. -/
theorem backedge_nodes (laws : StateLaws σ) {entering input : State σ} {nexts : List (State σ)} {h : HeaderInfo}
    (kept : h.keptByNexts entering nexts = true) (next : input ∈ nexts) :
    ∀ n ∈ entering.nodes, n ∈ input.nodes := by
  have one := List.all_eq_true.1 (Bool.and_eq_true_iff.1 kept).2 _ next
  have nodes := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 one).1).2
  intro n mem
  rw [← Bounds.nodes_same_eq laws _ _ nodes] at mem
  exact List.mem_of_mem_drop mem

/-- A root indexed by a captured range is indexed by disjoint places
and the capture refers to the type used for the versions. Both properties
are needed for writes through the parameter itself. -/
theorem backedge_projection (laws : StateLaws σ) {entering input : State σ}
    (wf : entering.WellFormed = true) (shares : SharesRoots entering input) {a : ArrivalAt σ} {v : SValuation}
    (cover : CoversUnder σ input a v) {r old : String} (first : entering.rootVer r = some old)
    {ty : σ.Ty} (typed : entering.tyOf old = some ty) :
    ApartIn ((entering.projectionOf r).bind (contentIn (evalAll σ v input))) ∧
    ∀ x, entering.projectionOf r = some x → (input.tyOf x).bind σ.referent = some ty := by
  cases formal : entering.formal? r with
  | none => simp [State.projectionOf, formal, ApartIn]
  | some d =>
    cases mode : d.mode with
    | none => simp [State.projectionOf, formal, mode, ApartIn, guard]
    | some m =>
      have projected : entering.projectionOf r = some d.capture := by
        simp [State.projectionOf, formal, mode, guard]
      have other : input.formal? r = some d := by
        rw [formal?_known shares.wf, shares.known, ← formal?_known wf, formal]
      obtain ⟨now, mem, eq⟩ := shares.roots (r, old) (mem_of_lookup _ first)
      obtain ⟨p, _, h⟩ := cover.2.2.2.1 (r, now) mem
      unfold RootAgreement at h
      dsimp only at h
      rw [other] at h
      obtain ⟨c, t, F⟩ := formalParts_of laws h
      have same : t = ty := Option.some.inj (F.verTy.symm.trans (eq.trans typed))
      subst t
      rw [projected, Option.bind_some, F.capture]
      constructor
      · intro b es ks got
        cases got
        have held := F.held
        simp only [captureTyped, Bool.and_eq_true] at held
        exact held.1.2
      · intro x name
        cases name
        have ok := ((Extend.wellFormed_iff.1 shares.wf).known (r, d) (known_of_formal other)).typed
        obtain ⟨u, hu, rest⟩ := CallWrites.any_some ok
        obtain ⟨w, hw, same⟩ := CallWrites.any_some rest
        have wu := laws.same_ty _ _ same
        exact hu.trans (congrArg some (wu.trans (Option.some.inj (hw.symm.trans F.entryTy))))

/-- In the input's own valuation each version the fold keeps has the
entering type. A property of its content follows by proving it of the
entering version and of the result of each checked version definition. -/
theorem listed_induction (laws : StateLaws σ) {entering input : State σ} (v : SValuation)
    (wf : input.WellFormed = true) {r old now : String} {ty : σ.Ty} {cs : List ChangedPlace}
    (tyFirst : entering.tyOf old = some ty) (tyOld : input.tyOf old = some ty)
    (listed : (entering.listedVersions input r old cs).lookup now = some .listed)
    (P : Differing → Option Held → Prop) (base : P .listed (contentIn (evalAll σ v input) old))
    (step : ∀ (known : String → Option Differing) (name : String) (k : Ver) (d : Differing),
      (∀ x e, known x = some e → input.tyOf x = some ty ∧ P e (contentIn (evalAll σ v input) x)) →
      k.differing σ r (entering.projectionOf r) cs known = some d →
      P d (nodeContent σ v (evalAll σ v input) input.tyOf ⟨name, .ver k, ty⟩)) :
    P .listed (contentIn (evalAll σ v input) now) := by
  let Good := fun (l : List (String × Differing)) => ∀ x d, (x, d) ∈ l →
    input.tyOf x = some ty ∧ P d (contentIn (evalAll σ v input) x)
  suffices good : Good (entering.listedVersions input r old cs) from (good _ _ (mem_of_lookup _ listed)).2
  unfold State.listedVersions
  refine Extend.foldl_inv Good _ (fun l n hn prev => ?_) _ ?_
  · have mem : n ∈ input.nodes := List.mem_of_mem_take (List.mem_reverse.1 hn)
    obtain ⟨name, kind, t⟩ := n
    cases kind with
    | val => exact prev
    | ver k =>
      dsimp only
      split
      · next same =>
        rw [tyFirst] at same
        have eq : t = ty := laws.same_ty _ _ same
        subst t
        split
        · next d checked =>
          intro x e hx
          rcases List.mem_cons.1 hx with eq | rest
          · cases eq
            refine ⟨tyOf_of_mem (wf_parts wf).1 mem, ?_⟩
            have value := node_content wf v mem
            change contentIn (evalAll σ v input) name = nodeContent σ v (evalAll σ v input) input.tyOf
              ⟨name, .ver k, ty⟩ at value
            rw [value]
            exact step _ name k d (fun y e got => prev _ _ (mem_of_lookup l got)) checked
          · exact prev _ _ rest
        · exact prev
      · exact prev
  · intro x d mem
    cases List.mem_singleton.1 mem
    exact ⟨tyOld, base⟩

end HeaderPlaces
end StateProof
end Kernel
