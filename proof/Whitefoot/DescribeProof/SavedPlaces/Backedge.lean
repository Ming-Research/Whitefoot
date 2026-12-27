import Whitefoot.StateProof.Header.NamedOverlay
import Whitefoot.DescribeProof.HeaderParts
import Whitefoot.StateProof.Header.Present
import Whitefoot.DescribeProof.SavedPlaces.Entering

/-!
# Places in the version on a further iteration [STATE-5]

When the input version agrees with the store, the overlay has the
same shapes as that input. For a shared root we follow just the held
paths, including slots added by a window growth.
The comparison uses coverage of the input only.
-/

namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.HeaderPlaces StateProof.AlikeProof

variable {σ : StateSetting}

theorem shape_node (w : Option Owned) : (w.map Owned.node).map Owned.shape = w.map Owned.shape := by
  cases w with
  | none => rfl
  | some w =>
    cases w <;> simp [Owned.node, Owned.shape, ofList_length]

/-- Alikeness gives the shapes along each path outside the exceptions. -/
theorem shapes_alike {free : Path → Bool} {x z : Owned} {q : Path}
    (same : ownedAlike free z x = true) (fixed : ∀ p, p <+: q → free p = false) : ShapesOn x z q := by
  intro p pre
  rcases ownedAlike_iff.1 same p with ⟨r, above, yes⟩ | eq
  · rw [fixed r (above.trans pre)] at yes
    cases yes
  · rw [CallWrites.shapeAt_some, CallWrites.shapeAt_some, ← shape_node, eq, shape_node]

/-- Supply the entering content and compare the overlay with the
store. The freedom to differ below other parameters is explicit. -/
theorem backedge_shapes (laws : StateLaws σ) {E I : State σ} {h : HeaderInfo} {nexts : List (State σ)}
    {a : ArrivalAt σ} {v : SValuation} {r old now : String} {ty : σ.Ty} {y x : Owned}
    (wf : E.WellFormed = true) (wi : I.WellFormed = true)
    (formed : h.formedIn E nexts = true) (kept : h.keptByNexts E nexts = true)
    (next : I ∈ nexts) (cover : CoversUnder σ I a v) (part : h.takesPart r = true)
    (first : E.rootVer r = some old) (last : I.rootVer r = some now) (typed : E.tyOf old = some ty)
    (finish : contentValue (evalAll σ v I) now = some y) {free : Path → Bool}
    (same : ownedAlike free y x = true) :
    ∃ o, contentValue (evalAll σ v E) old = some o ∧ ∀ q, (∀ p, p <+: q → free p = false) →
      ShapesOn x (headerOverlay σ (E.projectionOf r).isSome o x ty (h.placesOf r)) q := by
  obtain ⟨o, start⟩ := backedge_present laws wf wi kept next part first last typed finish
  have ok := (backedge_listed kept next part first last).1
  have ends := backedge_differs laws wf wi formed kept next cover part first last typed start finish
  exact ⟨o, start, fun _ => shapes_alike (FormsProof.partial_overlay laws ok ends same)⟩

/-- A parameter can be shared. No agreement of the two values
is needed here, only that a slot added since entry is backed by
the corresponding storage sequence. -/
theorem shared_named (laws : StateLaws σ) {E I : State σ} {h : HeaderInfo} {nexts : List (State σ)}
    {a : ArrivalAt σ} {v : SValuation} {r old now : String} {ty : σ.Ty} {y x : Owned}
    (wf : E.WellFormed = true) (wi : I.WellFormed = true)
    (formed : h.formedIn E nexts = true) (kept : h.keptByNexts E nexts = true)
    (next : I ∈ nexts) (cover : CoversUnder σ I a v) (part : h.takesPart r = true)
    (first : E.rootVer r = some old) (last : I.rootVer r = some now) (typed : E.tyOf old = some ty)
    (finish : contentValue (evalAll σ v I) now = some y) {q : Path} {l : HeaderLoc} {T : SPath} {el : σ.Ty}
    (ny : NamedPlaces.Named σ l (E.projectionOf r).isSome y ty T el q)
    (nx : NamedPlaces.Named σ l (E.projectionOf r).isSome x ty T el q)
    (fits : ∀ o, contentValue (evalAll σ v E) old = some o →
      NamedPlaces.GrowthFits (roomsAt σ (h.placesOf r) (E.projectionOf r).isSome ty) o x q) :
    ∃ o, contentValue (evalAll σ v E) old = some o ∧
      NamedPlaces.Named σ l (E.projectionOf r).isSome
        (headerOverlay σ (E.projectionOf r).isSome o x ty (h.placesOf r)) ty T el q := by
  obtain ⟨o, start⟩ := backedge_present laws wf wi kept next part first last typed finish
  have ok := (backedge_listed kept next part first last).1
  have ends := backedge_differs laws wf wi formed kept next cover part first last typed start finish
  exact ⟨o, start, NamedPlaces.Named.overlay laws ok ends (fits o start) ny nx⟩

/-- An ordinary root's version is the content of the store, so no
prefix is exempt from the comparison. -/
theorem ordinary_named (laws : StateLaws σ) {E I : State σ} {h : HeaderInfo} {nexts : List (State σ)}
    {a : ArrivalAt σ} {v : SValuation} {r old now : String} {ty : σ.Ty} {x : Owned}
    (wf : E.WellFormed = true) (wi : I.WellFormed = true)
    (formed : h.formedIn E nexts = true) (kept : h.keptByNexts E nexts = true)
    (next : I ∈ nexts) (cover : CoversUnder σ I a v) (part : h.takesPart r = true)
    (first : E.rootVer r = some old) (last : I.rootVer r = some now) (typed : E.tyOf old = some ty)
    (finish : contentValue (evalAll σ v I) now = some x) {q : Path} {l : HeaderLoc} {T : SPath} {el : σ.Ty}
    (n : NamedPlaces.Named σ l (E.projectionOf r).isSome x ty T el q) :
    ∃ o, contentValue (evalAll σ v E) old = some o ∧
      NamedPlaces.Named σ l (E.projectionOf r).isSome
        (headerOverlay σ (E.projectionOf r).isSome o x ty (h.placesOf r)) ty T el q := by
  obtain ⟨o, start, shapes⟩ := backedge_shapes laws wf wi formed kept next cover part first last typed finish
    (ownedAlike_refl (free := fun _ => false) x)
  exact ⟨o, start, n.of_shapes (shapes q (fun _ _ => rfl))⟩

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

/-- For an ordinary root, coverage identifies the incoming version
with the store. A parameter needs the growth condition only at
held paths. Ask for a content only after choosing a held place,
so an empty range needs no occupied slot. -/
theorem partial_held (laws : StateLaws σ) {E I : State σ} {h : HeaderInfo} {nexts : List (State σ)}
    {a : ArrivalAt σ} {v : SValuation} {r old now : String} {ty : σ.Ty}
    {locs : List HeaderLoc} {base : Option Place} {parent : Option Held}
    {refTy : Option σ.Ty} {g : Held} {z : Option Owned}
    (wf : E.WellFormed = true) (wi : I.WellFormed = true)
    (formed : h.formedIn E nexts = true) (kept : h.keptByNexts E nexts = true)
    (next : I ∈ nexts) (cover : CoversUnder σ I a v) (part : h.takesPart r = true)
    (first : E.rootVer r = some old) (last : I.rootVer r = some now) (typed : E.tyOf old = some ty)
    (growth : ∀ d, I.formal? r = some d → ∀ p ∈ heldPlaces g, ∀ q,
      RangeSource.versionPath ⟨r, "", E.projectionOf r, []⟩ base parent p = some q →
      ∀ o x, contentValue (evalAll σ v E) old = some o → rootContent I a r = some (.owned x) →
      NamedPlaces.GrowthFits (roomsAt σ (h.placesOf r) (E.projectionOf r).isSome ty) o x q)
    (n : NamesHeld σ locs r (E.projectionOf r) base parent (some ty) refTy g
      [contentValue (evalAll σ v I) now, ownedOf (rootContent I a r)])
    (value : ∀ o x, contentValue (evalAll σ v E) old = some o → rootContent I a r = some (.owned x) →
      z = some (headerOverlay σ (E.projectionOf r).isSome o x ty (h.placesOf r))) :
    NamesHeld σ locs r (E.projectionOf r) base parent (some ty) refTy g [z] := by
  intro p hp
  obtain ⟨d, hd, root, mode, q, T, t, el, path, ht, he, all⟩ := n p hp
  have eq : t = ty := (Option.some.inj ht).symm
  subst t
  refine ⟨d, hd, root, mode, q, T, ty, el, path, rfl, he, ?_⟩
  intro c hc
  rw [List.mem_singleton] at hc
  subst c
  obtain ⟨x, finish, named⟩ := all _ List.mem_cons_self
  cases formal : I.formal? r with
  | none =>
    obtain ⟨o, start, overlay⟩ := ordinary_named laws wf wi formed kept next cover part first last typed finish named
    obtain ⟨b, here, same, _⟩ := HeaderBinder.plain_agrees cover formal last
    rw [Writes.contentValue_eq] at finish
    refine ⟨_, value o x start ?_, overlay⟩
    simp only [rootContent, formal, here, Option.bind_some, same]
    exact CallWrites.owned_of_some finish
  | some f =>
    obtain ⟨w, view, stored⟩ := all _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have present := CallWrites.owned_of_some view
    obtain ⟨o, start, overlay⟩ := shared_named laws wf wi formed kept next cover part first last typed
      finish named stored (fun o ho => growth f formal p hp q path o w ho present)
    exact ⟨_, value o w start present, overlay⟩

end Kernel.DescribeProof.SavedPlaces
