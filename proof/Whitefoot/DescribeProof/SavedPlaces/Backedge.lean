module

public import Whitefoot.StateProof.CallWrites.Roots
public import Whitefoot.StateProof.Header.NamedOverlay
public import Whitefoot.StateProof.Header.Present
public import Whitefoot.DescribeProof.SavedPlaces.Entering

/-!
# Places in the version on a further iteration [STATE-5]

A parameter's version may differ from storage. Follow each held
path in both, including slots added by a window growth.
-/

@[expose] public section


namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.HeaderPlaces

variable {σ : StateSetting}

/-- A parameter can be shared. No agreement of the two values
is needed here, only the same tags above the place. -/
theorem shared_named (laws : StateLaws σ) {E I : State σ} {h : HeaderInfo} {nexts : List (State σ)}
    {a : ArrivalAt σ} {v : SValuation} {r old now : String} {ty : σ.Ty} {y x : Owned}
    (wf : E.WellFormed = true) (wi : I.WellFormed = true)
    (formed : h.formedIn E nexts = true) (kept : h.keptByNexts E nexts = true)
    (next : I ∈ nexts) (cover : CoversUnder σ I a v) (part : h.takesPart r = true)
    (first : E.rootVer r = some old) (last : I.rootVer r = some now) (typed : E.tyOf old = some ty)
    (finish : contentValue (evalAll σ v I) now = some y) {q : Path} {l : HeaderLoc} {T : SPath} {el : σ.Ty}
    (ny : NamedPlaces.Named σ l (E.projectionOf r).isSome y ty T el q)
    (nx : NamedPlaces.Named σ l (E.projectionOf r).isSome x ty T el q)
    (same : NamedPlaces.TagsKept (some y) (some x) q) :
    ∃ o, contentValue (evalAll σ v E) old = some o ∧
      NamedPlaces.Named σ l (E.projectionOf r).isSome
        (headerOverlay σ (E.projectionOf r).isSome o x ty (h.placesOf r)) ty T el q ∧
      NamedPlaces.TagsFrom (some y) (some x)
        (some (headerOverlay σ (E.projectionOf r).isSome o x ty (h.placesOf r))) q := by
  obtain ⟨o, start⟩ := backedge_present laws wf wi kept next part first last typed finish
  have ok := (backedge_listed kept next part first last).1
  have ends := backedge_differs laws wf wi formed kept next cover part first last typed start finish
  exact ⟨o, start, NamedPlaces.Named.overlay laws ok ends same ny nx⟩

open StateProof.SavedInput StateProof.Iterations

/-- A partial header version can retain the old node when the list
is empty. Otherwise the header node takes its listed parts from the
arrival. Both cases give the same overlay expression. -/
theorem partial_value {S : State σ} {w : SValuation} {old name : String}
    {pj : Bool} {ty : σ.Ty} {cs : List ChangedPlace} {o x : Owned}
    (wf : S.WellFormed = true) (typed : S.tyOf old = some ty)
    (start : contentValue (evalAll σ w S) old = some o)
    (partial_ : cs.any ChangedPlace.whole = false)
    (made : (name = old ∧ cs = []) ∨
      ((⟨name, .ver (.header old cs pj), ty⟩ : SNode σ) ∈ S.nodes ∧ w.own name = some (.owned x))) :
    contentValue (evalAll σ w S) name = some (headerOverlay σ pj o x ty cs) := by
  rcases made with ⟨rfl, rfl⟩ | ⟨node, own⟩
  · exact start
  · rw [Writes.contentValue_eq, header_over wf w node (by simp [partial_]) start typed own]
    rfl

/-- Ask for a content only after choosing a held place, so an empty
range needs no occupied slot. -/
theorem partial_held (laws : StateLaws σ) {E I : State σ} {h : HeaderInfo} {nexts : List (State σ)}
    {a : ArrivalAt σ} {v : SValuation} {r old now : String} {ty : σ.Ty}
    {locs : List HeaderLoc} {base : Option Place} {parent : Option Held}
    {refTy : Option σ.Ty} {g : Held} {z : Option Owned}
    (wf : E.WellFormed = true) (wi : I.WellFormed = true)
    (formed : h.formedIn E nexts = true) (kept : h.keptByNexts E nexts = true)
    (next : I ∈ nexts) (cover : CoversUnder σ I a v) (part : h.takesPart r = true)
    (first : E.rootVer r = some old) (last : I.rootVer r = some now) (typed : E.tyOf old = some ty)
    (n : NamesHeld σ locs r (E.projectionOf r) base parent (some ty) refTy g
      [contentValue (evalAll σ v I) now, ownedOf (rootContent I a r)])
    (value : ∀ o x, contentValue (evalAll σ v E) old = some o → rootContent I a r = some (.owned x) →
      z = some (headerOverlay σ (E.projectionOf r).isSome o x ty (h.placesOf r))) :
    NamesHeld σ locs r (E.projectionOf r) base parent (some ty) refTy g [z, ownedOf (rootContent I a r)] := by
  intro p hp
  obtain ⟨d, hd, root, mode, q, T, t, el, path, ht, he, tags, all⟩ := n p hp
  have eq : t = ty := (Option.some.inj ht).symm
  subst t
  obtain ⟨x, finish, named⟩ := all _ List.mem_cons_self
  obtain ⟨w, view, stored⟩ := all _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have present := CallWrites.owned_of_some view
  have both := tags _ List.mem_cons_self _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have alike := both
  rw [finish, view] at alike
  obtain ⟨o, start, overlay, from_⟩ := shared_named laws wf wi formed kept next cover part first last typed
    finish named stored alike
  have here := value o w start present
  refine ⟨d, hd, root, mode, q, T, ty, el, path, rfl, he, ?_, ?_⟩
  · refine (tags.mono (List.subset_cons_self _ _)).cons List.mem_cons_self ?_
    rw [here]
    rw [← finish, ← view] at from_
    exact from_.agree both.symm (.refl _ _)
  intro c hc
  rcases List.mem_cons.1 hc with eq | rest
  · rw [eq]
    exact ⟨_, here, overlay⟩
  · exact all c (List.mem_cons_of_mem _ rest)

end Kernel.DescribeProof.SavedPlaces
