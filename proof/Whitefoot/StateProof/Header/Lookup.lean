module

public import Whitefoot.StateProof.Header.Observed

/-!
# What a plain path reads to select a place [REF-1, STATE-5]

Record the parts required by a lookup in physical coordinates of the
root version. A final part need only exist. A lookup below that part
requires a value there. A length test records admission of the captured
offset, while the other layout words are read in full.
-/

@[expose] public section


namespace Kernel.StateProof.HeaderLookup

variable {σ : StateSetting}

inductive Need where
  | tag (t : Nat)
  | count (n : Nat)
  | room (i : Nat)
  | word (bits : Nat) (signed : Bool) (value : Int)
  | admits (offset : Int)
  | childAt (i : Nat) (rest : Need)

/-- A demand follows only aggregates. The presence of a child is
required only for a demand that continues through it. -/
inductive Holds : Need → Owned → Prop where
  | tag {hp t ps} : Holds (.tag t) (.agg hp t ps)
  | count {hp t} {ps : Parts} {n} (size : ps.length = n) : Holds (.count n) (.agg hp t ps)
  | room {hp t ps i} (lt : i < ps.length) : Holds (.room i) (.agg hp t ps)
  | word {b s z} : Holds (.word b s z) (.int b s z)
  | admits {b s n z} (lo : 0 ≤ z) (hi : z < n) : Holds (.admits z) (.int b s n)
  | childAt {hp t ps i w d} (child : (ps.get? i).join = some w) (rest : Holds d w) :
      Holds (.childAt i d) (.agg hp t ps)

def Need.under (q : Path) (d : Need) : Need := q.foldr Need.childAt d

theorem Holds.atPath {d : Need} {w : Owned} {p : Path} (h : Holds (d.under p) w) :
    ∃ a, w.at? p = some a ∧ Holds d a := by
  induction p generalizing w with
  | nil => exact ⟨w, rfl, h⟩
  | cons i p ih =>
    change Holds (.childAt i (d.under p)) w at h
    cases h with
    | childAt child rest =>
      obtain ⟨a, ha, hd⟩ := ih rest
      refine ⟨a, ?_, hd⟩
      rw [show i :: p = [i] ++ p from rfl, rel_at?_append, at_part, child]
      exact ha

/-- The descriptor of an indexed place has the same tag and width.
Only the slot sequence below it can grow. -/
structure SlotReads (σ : StateSetting) (ty : σ.Ty) (z : Int) (a b : Owned) : Prop where
  header : SameHeader a b
  length : ∀ p, σ.measurePath ty a "len" = some p →
    Holds (Need.under p (.admits z)) a ∧ Holds (Need.under p (.admits z)) b
  other : ∀ p ∈ layoutPaths σ ty a (.slot z), σ.measurePath ty a "len" ≠ some p →
    ∃ bits sign v, Holds (Need.under p (.word bits sign v)) a ∧ Holds (Need.under p (.word bits sign v)) b

theorem SlotReads.slot (laws : StateLaws σ) {ty : σ.Ty} {z : Int} {a b : Owned}
    (r : SlotReads σ ty z a b) : σ.slot ty a z = σ.slot ty b z := by
  refine (laws.slot_admitted ty a b z r.header.1 r.header.2 ?_ ?_).2
  · intro p hp
    obtain ⟨l, u⟩ := r.length p hp
    obtain ⟨_, ha, h⟩ := l.atPath
    obtain ⟨_, hb, k⟩ := u.atPath
    rw [ha, hb]
    cases h with
    | admits lo hi =>
      cases k with
      | admits _ hi' => simp [lengthAdmits, lo, hi, hi']
  · intro p hp hn
    obtain ⟨_, _, _, l, u⟩ := r.other p hp hn
    obtain ⟨_, ha, h⟩ := l.atPath
    obtain ⟨_, hb, k⟩ := u.atPath
    rw [ha, hb]
    cases h
    cases k
    rfl

/-- A finite list of observations suffices to replay a lookup. Both
contents meet the same demands. Neither a loop nor a holder is needed. -/
structure Replay (reads : List Need) (result : Owned → Prop) (y x : Owned) : Prop where
  version : ∀ d ∈ reads, Holds d y
  store : ∀ d ∈ reads, Holds d x
  resolve : ∀ w, (∀ d ∈ reads, Holds d w) → result w

theorem Replay.whole {ds : List Need} {P : Owned → Prop} {y x : Owned}
    (r : Replay ds P y x) : Replay ds P x x := ⟨r.store, r.store, r.resolve⟩


/-- The path of a projected element in the root version is relative
to the entry capture. Keep its physical address and its selectors. -/
structure Projection (σ : StateSetting) where
  capture : Held
  refTy : σ.Ty

/-- Resolve the first subscript of a projected capture before consulting
the version. Its remaining path starts in the selected child. -/
def ProjectedWalk (σ : StateSetting) (idx : String → Option Int) (path : SPath)
    (cap : Projection σ) (g : Held) (w : Owned) : Prop :=
  ∃ b es ks key rest z p q el,
    cap.capture = .range b es ks ∧ path = .index key :: rest ∧ idx key = some z ∧ 0 ≤ z ∧
    derefStep cap.capture (.index z.toNat) = some (.inl p) ∧
    (es.find? fun e => e.covers p) = some q ∧
    ((σ.referent cap.refTy).bind σ.element) = some el ∧
    let at_ := es.idxOf q :: p.path.drop q.path.length
    if rest.isEmpty then (w.setAt at_ none).isSome = true ∧ g = .ref p ks
    else ∃ a tail ty, w.at? at_ = some a ∧ walkPath σ idx a el rest = some (tail, ty) ∧
      g = .ref ⟨p.root, p.path ++ tail⟩ ks

/-- Address, including the projection's selectors. For an ordinary
root the selectors come from the holder itself. -/
def Resolves (σ : StateSetting) (idx : String → Option Int) (path : SPath) (base : Place)
    (ty : σ.Ty) (proj : Option (Projection σ)) (g : Held) (w : Owned) : Prop :=
  match proj with
  | none => ∃ q t ks, walkPath σ idx w ty path = some (q, t) ∧ g = .ref ⟨base.root, base.path ++ q⟩ ks
  | some cap => ProjectedWalk σ idx path cap g w

abbrev Lookup (σ : StateSetting) (idx : String → Option Int) (path : SPath) (base : Place)
    (ty : σ.Ty) (proj : Option (Projection σ)) (g : Held) (ds : List Need) (y x : Owned) : Prop :=
  Replay ds (Resolves σ idx path base ty proj g) y x

/-- Projected addressing consumes the capture in its original order.
The name of the capture matters only to identify that this is a projection. -/
theorem ProjectedWalk.address {idx : String → Option Int} {path : SPath} {cap : Projection σ}
    {g : Held} {w : Owned} (h : ProjectedWalk σ idx path cap g w)
    (src : RangeSource) (proj : src.projection.isSome = true) (base : Option Place) :
    (src.address σ idx base (some cap.capture) (some cap.capture) (some cap.refTy) (some w) path).map
      (fun a => Held.ref a.1 cap.capture.selectors) = some g := by
  obtain ⟨b, es, ks, key, rest, z, p, q, el, hc, rfl, hz, lo, step, found, elem, restOk⟩ := h
  obtain ⟨name, hn⟩ := Option.isSome_iff_exists.1 proj
  rw [hc] at step ⊢
  dsimp only at restOk
  split at restOk
  · rename_i empty
    obtain ⟨has, rfl⟩ := restOk
    simp [RangeSource.address, RangeSource.elementAddress, RangeSource.versionPath, hn,
      hz, lo, step, found, elem, empty, has, Held.selectors, guard]
  · rename_i nonempty
    obtain ⟨a, tail, t, ha, walk, rfl⟩ := restOk
    simp [RangeSource.address, RangeSource.elementAddress, RangeSource.versionPath, hn,
      hz, lo, step, found, elem, nonempty, ha, walk, Held.selectors, guard]

end Kernel.StateProof.HeaderLookup
