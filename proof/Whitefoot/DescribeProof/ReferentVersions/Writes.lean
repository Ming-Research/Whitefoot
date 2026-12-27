import Whitefoot.DescribeProof.ReferentVersions.Carry
import Whitefoot.DescribeProof.ReferentVersions.Slots
import Whitefoot.StateProof.Header.Observed

/-!
# Writes to a parameter version (#2199)

A write takes one path in the selected version. Inside a projection its
first step selects an element, so only the tail is a path of the element
type. Other roots keep the contents of the version looked up before the
write, even where the act allocates versions for several possible targets.
-/

namespace Kernel.ReferentVersions

open StateProof StateProof.Writes StateProof.Growing StateProof.Extend

variable {σ : StateSetting} {ty : σ.Ty} {q : Path} {x y z : Owned}

/-- Evidence needed at the value being edited. A whole replacement
needs only the type of the new value. -/
def FitsPart (σ : StateSetting) (ty : σ.Ty) (x : Owned) (q : Path) (y : Owned) : Prop :=
  match q with
  | [] => σ.typed y ty = true
  | i :: tail => ∃ t, TypeLeads σ (tagsIn x) ty (i :: tail) t ∧
      (x.at? (i :: tail)).isSome = true ∧ σ.typed y t = true

theorem FitsPart.replaced (fits : FitsPart σ ty x q y) (laws : StateLaws σ)
    (typed : σ.typed x ty = true) (put : x.setAt q (some y) = some z) :
    σ.typed z ty = true := by
  cases q with
  | nil => rw [HeaderPlaces.setAt_nil] at put; cases put
  | cons i tail =>
    obtain ⟨t, way, present, part⟩ := fits
    exact laws.part_replaced x y z ty t _ typed way present part put

/-- The physical representation of a range need not itself be a
value of the backing container's type. -/
theorem projected_put (laws : StateLaws σ) {i : Nat}
    (base : ReadBase σ ty (some x) true)
    (fits : ∀ el, σ.element ty = some el → ∀ a, x.at? [i] = some a → FitsPart σ el a q y)
    (present : (x.at? [i]).isSome = true)
    (put : x.setAt (i :: q) (some y) = some z) : ReadBase σ ty (some z) true := by
  obtain ⟨el, a, elem, eq, each⟩ := base
  cases eq
  refine ⟨el, z, elem, rfl, ?_⟩
  intro j b has
  by_cases same : i = j
  · subst j
    cases q with
    | nil =>
      obtain ⟨c, old⟩ := Option.isSome_iff_exists.mp present
      have eq := Option.some.inj (has.symm.trans (setAt_reads [] i x z _ put).1)
      subst b
      exact fits el elem c old
    | cons k rest =>
      obtain ⟨c, d, old, edit, set⟩ := setAt_cons put
      have eq := Option.some.inj (has.symm.trans (setAt_reads [] i x z _ set).1)
      subst b
      exact (fits el elem c old).replaced laws (each i c old) edit
  · rw [(setAt_reads q i x z _ put).2 [j] (fun h => same (List.cons_prefix_cons.mp h).1)
      (fun h => same (List.cons_prefix_cons.mp h).1.symm)] at has
    exact each j b has

variable {st T : State σ} {v u : SValuation} {a b : ArrivalAt σ}
  {root old ver ref : String} {p0 p : Place} {c : Option Held} {path : SPath} {wk : WriteKind}

/-- Keep the lookup as well as the membership information in `Wrote`.
Well-formedness alone does not assert uniqueness of root keys. -/
def OthersKept (st T : State σ) (u : SValuation) (root : String) : Prop :=
  ∀ r n, r ≠ root → T.rootVer r = some n → ∃ o, st.rootVer r = some o ∧
    contentIn (evalAll σ u T) n = contentIn (evalAll σ u T) o

theorem direct_others (W : Wrote st (st.perform (.write root path wk ver)) a u root old ty p0 p q c) :
    OthersKept st (st.perform (.write root path wk ver)) u root := by
  obtain ⟨_, eq, _⟩ := write_shape W.rootVer W.oldTy (path.canonical st.canon) (st.canonWrite wk)
  intro r n ne found
  refine ⟨n, ?_, rfl⟩
  simp only [State.perform, eq, setRoot_rootVer_ne _ _ ne, addNode_rootVer] at found
  exact found

theorem through_others {t : RefTarget}
    (W : Wrote st (st.perform (.through ref path wk ver)) a u t.root old ty p0 p q c)
    (well : st.WellFormed = true) (formed : (Act.through ref path wk ver).formedIn st = true)
    (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected u (evalAll σ u st)) = [t]) :
    OthersKept st (st.perform (.through ref path wk ver)) u t.root := by
  obtain ⟨pre, post, split, no⟩ := selected_split one
  have mem : t ∈ (st.targetsOf st.nodes.length ref).filter (RefTarget.selected u (evalAll σ u st)) :=
    by rw [one]; exact List.mem_cons_self
  have sel := (List.mem_filter.1 mem).2
  have wf := wellFormed_iff.1 well
  obtain ⟨_, _, _, _, _, _, keep⟩ := writeThrough_contents wf (through_formed wf formed)
    split sel no W.rootVer W.oldTy (S := st.perform (.through ref path wk ver)) rfl
  intro r n ne found
  obtain ⟨o, was, same, _⟩ := keep r n ne found
  exact ⟨o, was, same⟩

/-- Both write forms reduce the property of every surviving parameter
to the one physical edit, or to its old content in the new store. -/
theorem AtFormals.wrote
    {P Q : String → FormalReads → σ.Ty → Held → Option Owned → Prop}
    (before : AtFormals st u P) (well : st.WellFormed = true)
    (W : Wrote st T a u root old ty p0 p q c) (other : OthersKept st T u root)
    (mine : ∀ d t h x y, st.formal? root = some d → P root d t h (ownedOf x) →
      Written q c x y → Q root d t h (ownedOf y))
    (beside : ∀ r d t h x, r ≠ root → st.formal? r = some d → P r d t h x → Q r d t h x) :
    AtFormals T u Q := by
  intro r d formal
  have was : st.formal? r = some d :=
    (formal?_of_eq W.rooted.known W.rooted.names r).symm.trans formal
  obtain ⟨o, t, h, rv, type, cap, prop⟩ := before r d was
  obtain ⟨entry, capture⟩ := wf_known well (r, d) (known_of_formal was)
  obtain ⟨n, found⟩ := Option.isSome_iff_exists.mp (W.keeps r (by rw [rv]; rfl))
  refine ⟨n, t, h, found, (W.same.types _ (has_of_isVer entry)).trans type,
    (W.same.content _ (has_of_isVal capture)).trans cap, ?_⟩
  by_cases eq : r = root
  · subst r
    have same := Option.some.inj (rv.symm.trans W.rootVer)
    subst o
    rw [contentValue_eq] at prop ⊢
    exact mine d t h _ _ was prop (W.mine (root, n) (mem_of_lookup _ found) rfl).2
  · obtain ⟨prev, prevRoot, keep⟩ := other r n eq found
    have same := Option.some.inj (prevRoot.symm.trans rv)
    subst prev
    rw [contentValue_eq, keep, W.same.content o (has_of_isVer (wf_rootVer well (r, o) (mem_of_lookup _ rv))),
      ← contentValue_eq]
    exact beside r d t h _ eq was prop

end Kernel.ReferentVersions
