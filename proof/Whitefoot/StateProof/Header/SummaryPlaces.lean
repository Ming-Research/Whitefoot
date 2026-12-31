module

public import Whitefoot.StateProof.Header.HeldPlaces
public import Whitefoot.StateProof.Header.SavedNames

/-!
# A saved location as the source of a later reference [STATE-5]

The incoming location's steps below a cover are still available as
a witness. Plain locations instead acquire fresh subscript names.
The same change of steps works for every content of the root.
-/

@[expose] public section


namespace Kernel.StateProof.SavedInput

open NamedPlaces HeaderSummary Locations

variable {σ : StateSetting} {S E I : State σ} {x r : String} {l : HeaderLoc} {h : HeaderInfo}

private theorem named_shape : ∀ (p : SPath) (k : String), (SavedPaths.namedFrom k p).shape = p.shape
  | [], _ => rfl
  | s :: p, k => by
    cases s <;> simp only [SavedPaths.namedFrom, SPath.shape, List.map_cons] <;>
      exact congrArg (List.cons _) (named_shape p _)

private theorem plain_storage (plain : l.plain = true) : l.path = l.storage := by
  have all := (Bool.and_eq_true_iff.1 plain).2
  unfold HeaderLoc.path HeaderLoc.storage shapeStorage
  generalize l.steps = steps at all ⊢
  induction steps with
  | nil => rfl
  | cons s steps ih =>
    rw [List.all_cons, Bool.and_eq_true] at all
    cases s with
    | run => cases all.1
    | place a =>
      have rest := ih all.2
      exact congrArg (List.cons a) rest

theorem summary_location {B : State σ} (wf : S.WellFormed = true) (hx : S.has x = true)
    (ht : h.target B r l ∈ S.targetsOf S.nodes.length x) (T : SPath) :
    ∃ d ∈ S.locationsOf (h.target B r l) x, d.root = l.root ∧ d.mode = l.mode ∧
      ∀ (pj : Bool) (o : Option Owned) (ty : σ.Ty),
        wildParts σ pj o ty (trail d T) = wildParts σ pj o ty (trail l T) := by
  cases plain : l.plain with
  | false =>
    exact ⟨l, locations_saved wf hx ht (by simp [HeaderInfo.target, plain]), rfl, rfl, fun _ _ _ => rfl⟩
  | true =>
    have cap : (h.target B r l).capture = .plain := by simp [HeaderInfo.target, plain]
    have loc := locations_direct wf hx ht (by rw [cap]; rfl) (fun _ => by rw [cap]; simp)
    have one : (h.target B r l).capture.isRun = false := by rw [cap]; rfl
    rw [rootLoc_one _ one, cap] at loc
    have test := plain
    simp only [HeaderLoc.plain, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at test
    obtain ⟨⟨cover, mode⟩, _⟩ := test
    refine ⟨_, loc, rfl, mode.symm, fun pj o ty => ?_⟩
    change wildParts σ pj o ty (shapeStorage ((h.indexPath r l.root l.path).shape ++ []) ++ ([] ++ lastOf none)) = _
    rw [List.append_nil, SavedPaths.indexPath_named, named_shape, storage_shape, plain_storage plain]
    simpa [trail, cover, mode, lastOf] using wild_star (σ := σ) l.storage pj o ty

theorem NamesHeld.summary {B : State σ} {nexts : List (State σ)} {ls : List HeaderLoc} {ver : String}
    {projection : Option String} {base : Option Place} {parent : Option Held}
    {ty refTy : Option σ.Ty} {g : Held} {cs : List (Option Owned)}
    (ok : HeaderFormed h E nexts) (describes : h.describesInput I = true)
    (hr : (r, ls) ∈ h.summaries) (hl : l ∈ ls) (hv : I.rootVer r = some ver) (empty : l.suffix = [])
    (wf : S.WellFormed = true) (hx : S.has x = true) (ht : h.target B r l ∈ S.targetsOf S.nodes.length x)
    (n : NamesHeld σ (I.allLocations ver) l.root projection base parent ty refTy g cs) :
    NamesHeld σ (S.locationsOf (h.target B r l) x) l.root projection base parent ty refTy g cs := by
  intro p hp
  obtain ⟨d, hd, root, mode, q, T, t, el, path, typed, ref, tags, all⟩ := n p hp
  obtain ⟨same, U, eq⟩ := trail_of_takes (takes_location ok describes hr hl hv hd root) empty T
  obtain ⟨f, hf, fr, fm, wild⟩ := summary_location wf hx ht U
  have modes := fm.trans same
  refine ⟨f, hf, fr, by rw [modes]; exact mode, q, U, t, el, path, typed, ref, tags, ?_⟩
  intro c hc
  obtain ⟨w, value, named⟩ := all c hc
  exact ⟨w, value, by rw [wild, eq]; exact named.along, named.stands⟩

end Kernel.StateProof.SavedInput
