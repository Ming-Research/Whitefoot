import Whitefoot.OwnProofs.TargetIdentities
import Whitefoot.OwnProofs.SelectorIdentities

/-!
# Part L4, block D. A reference's key sets across an edge [REF-1, PRE-1]

A key set a reference depends on before an edge is selected by one of the
reference's dependencies after it. Where the edge enters a head that may
rebind the reference, the head's identities take the values of this key set's
own location (`headerVal`), and the key set stands for the head's identity.
Another key set of the reference is read under another valuation, so the two
may share those identities. The map of target identities is renewed as it is
for the targets (`TargetIdentities.renew`).
-/

namespace Kernel
namespace KeySets

open Joins TargetIdentities SelectorIdentities

variable {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val val' v w : Valuation} {s : Store}
  {rt : Root → Option Ty} {act : ActId} {G G' : TargetMap} {q : Place} {l : Loc Ty} {k : Nat} {g : String}

theorem atKey_machine {t : Nat × String} (h : machineName t.2 = true) : G.atKey q t = some (.one q) := by
  simp [TargetMap.atKey, h]

theorem atKey_other {t : Nat × String} (h : machineName t.2 = false) : G.atKey q t = G t := by
  simp [TargetMap.atKey, h]

/-- The clauses of `Loc.selectsKey`. -/
structure Reads (tc : TypeCells Ty) (v : Valuation) (s : Store) (rt : Root → Option Ty) (act : ActId)
    (G : TargetMap) (q : Place) (l : Loc Ty) : Prop where
  known : l.known.steps.all StepR.placed = true
  suffix : ∀ p t suf crossed, l = .cover p t suf crossed → suf.all StepR.placed = true
  selects : locHolds tc v s act l [q] none = true
  typed : l.knownTyped tc v s rt act = true
  below : l.typedBelow tc v s rt (G.atKey q) (.ref q []) = true
  key : (RowEdit.addressTy tc s rt q).any tc.selects = true

theorem reads_iff : l.selectsKey tc v s rt act G q = true ↔ Reads tc v s rt act G q l := by
  unfold Loc.selectsKey
  constructor
  · intro h
    simp only [Bool.and_eq_true] at h
    refine ⟨h.1.1, ?_, h.2.1.1, h.2.1.2, h.2.2.1, h.2.2.2⟩
    rintro p t suf _ rfl
    exact h.1.2
  · intro h
    simp only [Bool.and_eq_true]
    refine ⟨⟨h.known, ?_⟩, ⟨h.selects, h.typed⟩, h.below, h.key⟩
    cases l with
    | path => rfl
    | cover p t suf _ => exact h.suffix p t suf _ rfl

omit [DecidableEq Ty] in
theorem resolved_of_placed (h : l.known.steps.all StepR.placed = true) : Joins.Resolved l := by
  intro x hx eq
  have := List.all_eq_true.mp h x hx
  rw [eq] at this
  cases this

/-- A head's cover for the key set reads it with no suffix. -/
theorem own_below {p : RPlace Ty} {t : Nat × String} {crossed : Crossed} (h : machineName t.2 = true) :
    Loc.typedBelow tc v s rt (G.atKey q) (.ref q []) (.cover p t [] crossed) = true := by
  simp [Loc.typedBelow, Loc.readsBelow, atKey_machine h, stepsFrom, basesTyped, Sel.wellFormed,
    Sel.matchesCapture, Held.targets, Held.base]

theorem stable_reads {t : Nat × String} (h : machineName t.2 = true) :
    StableAt t (fun l => l.selectsKey tc v s rt act G q = true) := by
  intro l p _ hl hr hp hm
  have old := reads_iff.mp hl
  obtain ⟨tail, eq⟩ := id hp
  obtain ⟨_, held⟩ := stable_known tc v s rt act [q] none (t := t) (l := l) (p := p)
    ⟨resolved_of_placed old.known, Bool.and_eq_true_iff.mpr ⟨old.selects, old.typed⟩⟩ hr hp hm
  obtain ⟨selects, typed⟩ := Bool.and_eq_true_iff.mp held
  refine reads_iff.mpr ⟨?_, ?_, selects, typed, own_below h, old.key⟩
  · have known := old.known
    rw [← eq, List.all_append] at known
    exact (Bool.and_eq_true_iff.mp known).1
  · rintro _ _ _ _ eq'
    cases eq'
    rfl

omit [DecidableEq Ty] in
theorem placed_header (h : Nat) (g : String) (r : SRoot) (pre : List StepTag) (ss : List (StepR Ty)) :
    (headerSteps h g r pre ss).all StepR.placed = ss.all StepR.placed := by
  induction ss generalizing pre with
  | nil => rfl
  | cons x ss ih =>
    simp only [headerSteps, List.all_cons, ih]
    congr 1
    cases x <;> rfl

theorem reads_header (hg : machineName g = true) (h : Reads tc v s rt act G q l) :
    Reads tc (headerVal k g l.known v) s rt act G q (l.atHeader k g) := by
  refine ⟨?_, ?_, (locHolds_atHeader k g l [q] none).trans h.selects, (known_header k g l).trans h.typed, ?_, h.key⟩
  · rw [known_atHeader]
    exact (placed_header k g l.known.root [] l.known.steps).trans h.known
  · intro p t suf _ eq
    cases l with
    | path => cases eq
    | cover =>
      cases eq
      rfl
  · cases l with
    | path => rfl
    | cover => exact own_below hg

/-- A location reads the same key set under two valuations that agree on its
symbols, and under two maps that agree on its identity. -/
theorem reads_congr (hv : ∀ i ∈ l.syms, w i = v i)
    (hG : ∀ p t suf crossed, l = .cover p t suf crossed → G'.atKey q t = G.atKey q t)
    (h : Reads tc v s rt act G q l) : Reads tc w s rt act G' q l := by
  have known : ∀ i ∈ l.known.steps.flatMap StepR.syms, w i = v i := fun i hi => hv i (Loc.mem_syms_of_known hi)
  refine ⟨h.known, h.suffix, (locHolds_congr l [q] none known).trans h.selects, ?_, ?_, h.key⟩
  · have typed := h.typed
    unfold Loc.knownTyped at typed ⊢
    rw [bases_congr _ _ known]
    exact typed
  · cases l with
    | path => rfl
    | cover p t suf _ =>
      have below := h.below
      have hs : ∀ i ∈ suf.flatMap StepR.syms, w i = v i := fun i hi => hv i (List.mem_append.mpr (.inr hi))
      have hm := hG p t suf _ rfl
      cases hg : G.atKey q t with
      | none => simp [Loc.typedBelow, Loc.readsBelow, hg] at below
      | some sel =>
        have eq := stepsFrom_congr (tc := tc) (store := s) sel suf hs
        have eb := bases_congr (tc := tc) (store := s) (rt := rt) suf (some sel) hs
        simpa only [Loc.typedBelow, Loc.readsBelow, hm, hg, eq, eb] using below

omit [DecidableEq Ty] in
/-- After a head's conversion a location names only the head's identities. -/
theorem header_loc_syms (l : Loc Ty) : ∀ i ∈ (l.atHeader k g).syms, i.keyed = machineName g := by
  intro i hi
  cases l with
  | path p => exact header_syms k g p.root [] p.steps i hi
  | cover p t suf _ =>
    simp only [Loc.atHeader, Loc.syms, List.flatMap_nil, List.append_nil] at hi
    exact header_syms k g p.root [] p.steps i hi

/-- The frame's valuation after a step, with a key set's own values for the
identities of key sets. -/
def rekey (val' v : Valuation) : Valuation := fun i => if i.keyed then v i else val' i

theorem rekey_vals (val' v : Valuation) : KeyVals val' (rekey val' v) := by
  intro i hi
  simp [rekey, hi]

theorem rekey_keyed {i : Sym} (hi : i.keyed = true) : rekey val' v i = v i := by simp [rekey, hi]

/-- Retain the key's captured positions and its handle's positions with
one substitution. The two selections may share a header identity [REF-1]. -/
theorem frozen_rekey {hs : List Place}
    (keys : ∀ i ∈ l.syms, i.keyed = false → val' i = v i)
    (handles : ∀ k, l.handlePart = some k → ∀ i ∈ k.syms, i.keyed = false → val' i = v i)
    (hit : l.selectsFrozenKey tc v s rt act G hs q = true) :
    FrozenKeyAt tc val' s rt act G hs q l := by
  refine ⟨rekey val' v, rekey_vals _ _, ?_⟩
  have keep (a : Loc Ty) (p : Place)
      (same : ∀ i ∈ a.syms, i.keyed = false → val' i = v i)
      (h : a.selectsKey tc v s (RowEdit.reachTy tc s rt hs) act G p = true) :
      a.selectsKey tc (rekey val' v) s (RowEdit.reachTy tc s rt hs) act G p = true := by
    refine reads_iff.mpr (reads_congr ?_ (fun _ _ _ _ _ => rfl) (reads_iff.mp h))
    intro i hi
    cases hk : i.keyed with
    | true => exact rekey_keyed hk
    | false => exact (rekey_vals val' v i hk).trans (same i hi hk)
  simp only [Loc.selectsFrozenKey, Bool.and_eq_true, Bool.or_eq_true] at hit ⊢
  refine ⟨⟨keep l q keys hit.1.1, hit.1.2⟩, hit.2.imp_right ?_⟩
  intro through
  obtain ⟨k, hk, chosen⟩ := (Option.any_eq_true _ _).mp through
  obtain ⟨p, hp, found⟩ := List.any_eq_true.mp chosen
  simp only [Bool.and_eq_true] at found
  obtain ⟨⟨read, ty⟩, reach⟩ := found
  exact (Option.any_eq_true _ _).mpr ⟨k, hk,
    List.any_eq_true.mpr ⟨p, hp, Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨keep k p (handles k hk) read, ty⟩, reach⟩⟩⟩

omit [DecidableEq Ty] in
/-- An identity a key set's location names on entry to a head stands for the
same selection in the renewed map: it is a key set's, or an earlier head's. -/
theorem renewed (h : KeyLoc k l) : ∀ p t suf crossed, l = .cover p t suf crossed →
    (renew k s act G).atKey q t = G.atKey q t := by
  rintro p t suf _ rfl
  have either : (machineName t.2 = true ∧ suf = []) ∨ (machineName t.2 = false ∧ t.1 < k) := h
  rcases either with ⟨m, _⟩ | ⟨m, lt⟩
  · rw [atKey_machine m, atKey_machine m]
  · rw [atKey_other m, atKey_other m]
    simp [renew, Nat.ne_of_lt lt]

theorem stable_rooted {t : Nat × String} (h : machineName t.2 = true) {A : SRoot → Prop} :
    StableAt t (fun l => A l.known.root ∧ l.selectsKey tc v s rt act G q = true) := by
  intro l p _ hl hr hp hm
  exact ⟨hr ▸ hl.1, stable_reads h hl.2 hr hp hm⟩

/-- Every key set a dependency selects before an edge is selected by one of
the same variable's dependencies after it, from a root of the same kind. -/
theorem transfer {rb : List String} {o a : AState Ty} (tr : Transfer k (o.atHeader k rb) a)
    (sep : AllSeparate (k + 1) k a.holders) (hc : CapturesCarried tc rb a val val' s act)
    (A : SRoot → Prop) {x : Holder Ty} (hx : x ∈ a.holders) (hv : x.invalid = none) :
    ∃ y ∈ o.holders, y.name = x.name ∧ y.invalid = none ∧
      ∀ q, (∃ d ∈ y.dependencies, A d.selector.known.root ∧ KeyAt tc val s rt act G q d.selector) →
        ∃ d ∈ x.dependencies, A d.selector.known.root ∧
          KeyAt tc val' s rt act (renew k s act G) q d.selector := by
  obtain ⟨y', hy', hn, hvy, kept⟩ := tr.refs x hx hv
  have mem : y' ∈ o.holders.map (Holder.atHeader k rb) := hy'
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp mem
  rw [Holder.atHeader_name] at hn
  rw [Holder.atHeader_invalid] at hvy
  refine ⟨y, hy, hn, hvy, ?_⟩
  rintro q ⟨d, hd, rooted, v, vals, reads⟩
  have own := keys_machine x.name
  by_cases hm : x.name ∈ rb
  · have hmy : rb.contains y.name = true := by rw [hn]; exact List.contains_iff_mem.mpr hm
    let h := headerVal k ("$keys" ++ y.name) d.selector.known v
    have start : Reads tc h s rt act G q (d.selector.atHeader k ("$keys" ++ y.name)) :=
      reads_header (keys_machine _) (reads_iff.mp reads)
    have moved : Reads tc (rekey val' h) s rt act G q (d.selector.atHeader k ("$keys" ++ y.name)) :=
      reads_congr (fun i hi => rekey_keyed ((header_loc_syms d.selector i hi).trans (keys_machine _)))
        (fun _ _ _ _ _ => rfl) start
    have root : A (d.selector.atHeader k ("$keys" ++ y.name)).known.root := by
      rw [known_atHeader]
      exact rooted
    obtain ⟨u, hu, rootU, at'⟩ := kept.2 (stable_rooted (tc := tc) (v := rekey val' h) (s := s) (rt := rt)
      (act := act) (G := G) (q := q) own (A := A))
      ((hasSet_atHeader hmy).mpr ⟨d, hd, root, reads_iff.mpr moved⟩)
    exact ⟨u, hu, rootU, _, rekey_vals _ _, reads_iff.mpr (reads_congr (fun _ _ => rfl)
      (renewed ((sep x hx).selectors u hu)) (reads_iff.mp at'))⟩
  · have hmy : ¬ rb.contains y.name = true := fun e => hm (hn ▸ List.contains_iff_mem.mp e)
    have same : y.atHeader k rb = y := by
      unfold Holder.atHeader
      rw [ite_eq_right hmy]
    rw [same] at kept
    obtain ⟨u, hu, rootU, at'⟩ := kept.2 (stable_rooted (tc := tc) (v := v) (s := s) (rt := rt) (act := act)
      (G := G) (q := q) own (A := A)) ⟨d, hd, rooted, reads⟩
    refine ⟨u, hu, rootU, rekey val' v, rekey_vals _ _, reads_iff.mpr (reads_congr ?_
      (renewed ((sep x hx).selectors u hu)) (reads_iff.mp at'))⟩
    intro i hi
    cases hk : i.keyed with
    | true => exact rekey_keyed hk
    | false =>
      rw [rekey_vals val' v i hk, ((hc x hx hv).2 hm).2 u hu i hi hk]
      exact (vals i hk).symm

/-- `keysShared` across an edge. -/
theorem edge_keys {rb : List String} {o a : AState Ty} {b : Body Ty} (tr : Transfer k (o.atHeader k rb) a)
    (sep : AllSeparate (k + 1) k a.holders) (hc : CapturesCarried tc rb a val val' s act)
    (hs : keysShared tc val s rt b act G o) : keysShared tc val' s rt b act (renew k s act G) a := by
  intro x hx hv held root q hq
  obtain ⟨y, hy, hn, hvy, kept⟩ := transfer (rt := rt) (G := G) tr sep hc
    (fun r => ∀ n, r = .state n → n ∈ b.atomicBinders) hx hv
  exact (hs y hy hvy held (by rw [hn]; exact root) q hq).imp id (kept q)

end KeySets
end Kernel
