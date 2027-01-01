module

public import Whitefoot.DescribeProof.Expressions.ThroughFound
public import Whitefoot.DescribeProof.LedRuns

/-!
# A known run reached only by a write through the reference (#2191)

The act need not mention the root. Both addresses use the projection's
coordinates, even if the binding supplying the reference is a copy.
Selecting a slot does not read its previous contents.
-/

@[expose] public section


namespace Kernel.LedAlike

open StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend StateProof.Bounds

variable {σ : StateSetting}

private theorem slot_address {st : State σ} {v : SValuation} {root ver cap ref i : String}
    {ty el : σ.Ty} {V : Owned} {b : RunBase} {es ks : List Place} {z : Int} {p : Place}
    (projection : st.projectionOf root = some cap) (at_ : st.rootVer root = some ver)
    (value : contentValue (evalAll σ v st) ver = some V) (count : V.partCount = es.length)
    (saved : contentIn (evalAll σ v st) cap = some (.range b es ks))
    (held : contentIn (evalAll σ v st) (st.canon ref) = some (.range b es ks))
    (refers : (st.tyOf (st.canon ref)).bind σ.referent = some ty) (element : σ.element ty = some el)
    (apart : placesApart es = true) (offset : contentIndex (evalAll σ v st) i = some z)
    (low : 0 ≤ z) (picked : es[z.toNat]? = some p) :
    (rangeAddress σ st v (st.rangeSource root ref) [.index i]) = some (p, [z.toNat]) ∧
      V.partAt [z.toNat] = true := by
  have loc := versionPath_projected (src := st.rangeSource root ref) projection (v.place root)
    (b := b) (ks := ks) apart picked
  have room : z.toNat < V.partCount := by
    rw [count]
    exact (List.getElem?_eq_some_iff.1 picked).1
  have slot := setAt_lt room none
  have inside : V.partAt [z.toNat] = true := by
    cases V <;> first | rfl | exact absurd room (Nat.not_lt_zero _)
  simp only [rangeAddress, show (st.rangeSource root ref).root = root from rfl,
    show (st.rangeSource root ref).ref = st.canon ref from rfl,
    show (st.rangeSource root ref).projection = some cap from projection,
    at_, Option.bind_some, saved, held, value]
  simp [RangeSource.address, RangeSource.elementAddress, offset, low, guard, derefStep,
    picked, loc, refers, element, slot, inside]

/-- At either kind of cut, the selected run slot is the address of the known
root and the address of the write. No other use, validity of a different
holder, or populated version element is required. -/
theorem through_slot (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true)
    {v : SValuation} {a : ArrivalAt σ} {root ver ref i : String} {d : FormalReads} {ty : σ.Ty}
    {t : RefTarget} {m : RangeMode} {b : RunBase} {es ks : List Place} {z : Int} {p : Place}
    (covers : CoversUnder σ st a v) (formal : st.formal? root = some d) (mode : d.mode = some m)
    (at_ : st.rootVer root = some ver) (typed : st.tyOf ver = some ty)
    (selected : t.selected v (evalAll σ v st) = true) (target : t.root = root)
    (run : t.capture = .formal m) (within : heldWithin σ st v t (st.canon ref) = true)
    (saved : contentIn (evalAll σ v st) d.capture = some (.range b es ks))
    (held : contentIn (evalAll σ v st) (st.canon ref) = some (.range b es ks))
    (refers : (st.tyOf (st.canon ref)).bind σ.referent = some ty)
    (offset : contentIndex (evalAll σ v st) (st.canon i) = some z)
    (low : 0 ≤ z) (picked : es[z.toNat]? = some p) :
    placeUnder σ st v root [.index i] = some p ∧
    throughPlace σ st v a.store ref t [.index i] = some p := by
  obtain ⟨base, located, agrees⟩ := covers.2.2.2.1 (root, ver) (mem_of_lookup _ at_)
  dsimp only at located agrees
  have placed : v.place root = some base := by rw [covers.2.1, located]
  have projection : st.projectionOf root = some d.capture := by
    rw [projection_of_formal formal, mode]; rfl
  obtain ⟨has_, parent⟩ := formal_base laws well agrees projection typed
  have fixed := canon_of_has well has_
  have holds := versionOf_of_agreement laws agrees
  have apart := versionOf_apart holds formal saved
  obtain ⟨_, _, _, el, _, _, _, element, _⟩ :=
    versionOf_projected holds formal (by rw [mode]; rfl) typed
  unfold VersionOf at holds
  rw [formal] at holds
  obtain ⟨_, _, cap, _, _, counted⟩ := holds
  rw [saved] at cap
  cases cap
  rw [ite_eq_right Bool.false_ne_true] at counted
  obtain ⟨V, value, count⟩ := counted.2.2.1 _ _ _ rfl
  constructor
  · unfold placeUnder placeAtPath
    rw [placed, at_]
    simp only [projection]
    have addr := slot_address (ref := d.capture) projection at_ value count saved
      (by rw [fixed]; exact saved) (by rw [fixed]; exact parent) element apart offset low picked
    exact congrArg (Option.map Prod.fst) addr.1
  · obtain ⟨n, mem, name⟩ := node_of_content held
    have hasRef := has_of_mem mem
    rw [name] at hasRef
    have fixedRef := canon_of_has well hasRef
    have addr := slot_address (ref := st.canon ref) projection at_ value count saved
      (by rw [fixedRef]; exact held) (by rw [fixedRef]; exact refers) element apart offset low picked
    simp [throughPlace, selected, guard, held, refers, SPath.canonical, selectedPlace,
      offset, low, element, derefStep, picked, target, run, Capture.source, Capture.below, within, addr.1,
      at_, value, FormsProof.part_backed addr.2]

/-- Continuing below a slot needs a populated version element. The same
suffix walk works for both the parameter's capture and a copy of it. -/
private theorem child_address (laws : StateLaws σ) {st : State σ} {v : SValuation}
    {root ver cap ref i : String} {ty el out : σ.Ty} {V W : Owned} {b : RunBase}
    {es ks : List Place} {z : Int} {p : Place} {rest : SPath} {q : Path}
    (projection : st.projectionOf root = some cap) (at_ : st.rootVer root = some ver)
    (value : contentValue (evalAll σ v st) ver = some V)
    (saved : contentIn (evalAll σ v st) cap = some (.range b es ks))
    (held : contentIn (evalAll σ v st) (st.canon ref) = some (.range b es ks))
    (refers : (st.tyOf (st.canon ref)).bind σ.referent = some ty) (element : σ.element ty = some el)
    (apart : placesApart es = true) (offset : contentIndex (evalAll σ v st) i = some z)
    (low : 0 ≤ z) (picked : es[z.toNat]? = some p)
    (clear : V.unmapped [z.toNat] = true) (first : V.at? [z.toNat] = some W) (fits : σ.typed W el = true) (more : rest ≠ [])
    (walk : walkPath σ (contentIndex (evalAll σ v st)) W el rest = some (q, out)) :
    (rangeAddress σ st v (st.rangeSource root ref) (.index i :: rest)) =
      some (⟨p.root, p.path ++ q⟩, z.toNat :: q) ∧ V.partAt (z.toNat :: q) = true := by
  have loc := versionPath_projected (src := st.rangeSource root ref) projection (v.place root)
    (b := b) (ks := ks) apart picked
  have address := address_of (σ := σ) (b := b) (ks := ks) offset low picked loc refers element
    (by simp) first walk
  have inside := FormsProof.partAt_below first clear (walk_inside laws fits more walk) (Writes.walk_ne_nil more walk)
  simp only [rangeAddress, show (st.rangeSource root ref).root = root from rfl,
    show (st.rangeSource root ref).ref = st.canon ref from rfl,
    show (st.rangeSource root ref).projection = some cap from projection,
    at_, Option.bind_some, saved, held, value]
  rw [List.singleton_append] at inside address
  simp [address, inside]

/-- The element witnesses are exactly those of `ReferentVersionsAt.through_element`.
Only the suffix is compared, in the two elements at the captured offset. -/
theorem through_child (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true)
    {v : SValuation} {a : ArrivalAt σ} {root ver ref i : String} {d : FormalReads} {ty : σ.Ty}
    {t : RefTarget} {m : RangeMode} {b : RunBase} {es ks : List Place} {z : Int} {p : Place}
    {V W X : Owned} {el out : σ.Ty} {rest : SPath} {q : Path}
    (covers : CoversUnder σ st a v) (formal : st.formal? root = some d) (mode : d.mode = some m)
    (at_ : st.rootVer root = some ver) (typed : st.tyOf ver = some ty)
    (selected : t.selected v (evalAll σ v st) = true) (target : t.root = root)
    (run : t.capture = .formal m) (within : heldWithin σ st v t (st.canon ref) = true)
    (saved : contentIn (evalAll σ v st) d.capture = some (.range b es ks))
    (held : contentIn (evalAll σ v st) (st.canon ref) = some (.range b es ks))
    (refers : (st.tyOf (st.canon ref)).bind σ.referent = some ty)
    (offset : contentIndex (evalAll σ v st) (st.canon i) = some z)
    (low : 0 ≤ z) (picked : es[z.toNat]? = some p)
    (value : contentValue (evalAll σ v st) ver = some V) (first : V.at? [z.toNat] = some W)
    (element : σ.element ty = some el) (fits : σ.typed W el = true)
    (actual : ownedAt a.store p = some X) (more : rest ≠ [])
    (alike : walkPath σ (contentIndex (evalAll σ v st)) W el (rest.canonical st.canon) =
      walkPath σ (contentIndex (evalAll σ v st)) X el (rest.canonical st.canon))
    (walk : walkPath σ (contentIndex (evalAll σ v st)) X el (rest.canonical st.canon) = some (q, out)) :
    placeUnder σ st v root (.index i :: rest) = some ⟨p.root, p.path ++ q⟩ ∧
    throughPlace σ st v a.store ref t (.index i :: rest) = some ⟨p.root, p.path ++ q⟩ := by
  obtain ⟨base, located, agrees⟩ := covers.2.2.2.1 (root, ver) (mem_of_lookup _ at_)
  dsimp only at located agrees
  have placed : v.place root = some base := by rw [covers.2.1, located]
  have projection : st.projectionOf root = some d.capture := by
    rw [projection_of_formal formal, mode]; rfl
  obtain ⟨has_, parent⟩ := formal_base laws well agrees projection typed
  have fixed := canon_of_has well has_
  have apart := versionOf_apart (versionOf_of_agreement laws agrees) formal saved
  have holds := versionOf_of_agreement laws agrees
  unfold VersionOf at holds
  rw [formal] at holds
  obtain ⟨_, _, cap, _, _, counted⟩ := holds
  rw [saved] at cap
  cases cap
  rw [ite_eq_right Bool.false_ne_true] at counted
  obtain ⟨V1, value1, count⟩ := counted.2.2.1 _ _ _ rfl
  rw [value] at value1
  cases value1
  have room : z.toNat < V.partCount := by
    rw [count]
    exact (List.getElem?_eq_some_iff.1 picked).1
  have steps : rest.canonical st.canon ≠ [] := by simpa [SPath.canonical] using more
  constructor
  · unfold placeUnder placeAtPath
    rw [placed, at_]
    simp only [projection]
    have addr := child_address laws (ref := d.capture) projection at_ value saved
      (by rw [fixed]; exact saved) (by rw [fixed]; exact parent) element apart offset low picked
      (slot_clear room) first fits steps (alike.trans walk)
    exact congrArg (Option.map Prod.fst) addr.1
  · obtain ⟨n, mem, name⟩ := node_of_content held
    have hasRef := has_of_mem mem
    rw [name] at hasRef
    have fixedRef := canon_of_has well hasRef
    have addr := child_address laws (ref := st.canon ref) projection at_ value saved
      (by rw [fixedRef]; exact held) (by rw [fixedRef]; exact refers) element apart offset low picked
      (slot_clear room) first fits steps (alike.trans walk)
    have canon : SPath.canonical (.index i :: rest) st.canon =
        .index (st.canon i) :: rest.canonical st.canon := rfl
    simp [throughPlace, selected, guard, held, refers, canon, selectedPlace,
      offset, low, element, derefStep, picked, target, run, Capture.source, Capture.below, within, addr.1,
      at_, value, FormsProof.part_backed addr.2,
      steps, actual, walk]

end Kernel.LedAlike
