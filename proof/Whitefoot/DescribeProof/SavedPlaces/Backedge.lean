module

public import Whitefoot.DescribeProof.SavedPlaces.NextValue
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

open StateProof.SavedInput StateProof.Iterations StateProof.NamedPlaces

/-- A parameter can be shared. No agreement of the two values
is needed here, only the same kinds above the place. Ask for a content only after
choosing a held place, so an empty range needs no occupied slot. -/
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
  obtain ⟨d, hd, root, mode, ks, s, T, t, el, path, ht, he, steps, all⟩ := n p hp
  obtain ⟨one, hy⟩ := all _ List.mem_cons_self
  obtain ⟨two, hx⟩ := all _ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨y, finish⟩ := Option.isSome_iff_exists.1 one
  obtain ⟨x, view⟩ := Option.isSome_iff_exists.1 two
  rw [finish] at hy
  rw [view] at hx
  obtain ⟨o, start⟩ := backedge_present laws wf wi kept next part first last typed finish
  have ok := (backedge_listed kept next part first last).1
  have ends := backedge_differs laws wf wi formed kept next cover part first last typed start finish
  refine ⟨d, hd, root, mode, ks, s, T, t, el, path, ht, he, steps, fun c hc => ?_⟩
  rcases List.mem_cons.1 hc with eq | rest
  · rw [eq, value o x start (CallWrites.owned_of_some view)]
    exact ⟨rfl, hy.overlay laws ok ends hx⟩
  · exact all c (List.mem_cons_of_mem _ rest)

end Kernel.DescribeProof.SavedPlaces
