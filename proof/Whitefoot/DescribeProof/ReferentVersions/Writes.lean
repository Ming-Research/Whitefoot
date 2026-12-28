import Whitefoot.DescribeProof.ReferentVersions.Carry
import Whitefoot.DescribeProof.ReferentVersions.Slots
import Whitefoot.StateProof.Header.Observed
import Whitefoot.StateProof.Follows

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

/-- Replacing a whole value can also initialize a vacant place. -/
def FitsEdit (σ : StateSetting) (ty : σ.Ty) (x : Option Owned) (q : Path) (y : Owned) : Prop :=
  match q with
  | [] => σ.typed y ty = true
  | i :: tail => ∀ a, x = some a → FitsPart σ ty a (i :: tail) y

/-- The physical representation of a range need not itself be a
value of the backing container's type. -/
theorem projected_put (laws : StateLaws σ) {i : Nat}
    (base : ReadBase σ ty (some x) true)
    (fits : ∀ el, σ.element ty = some el → FitsEdit σ el (x.at? [i]) q y)
    (put : x.setAt (i :: q) (some y) = some z) : ReadBase σ ty (some z) true := by
  obtain ⟨el, a, elem, eq, each⟩ := base
  cases eq
  refine ⟨el, z, elem, rfl, ?_⟩
  intro j b has
  by_cases same : i = j
  · subst j
    cases q with
    | nil =>
      have eq := Option.some.inj (has.symm.trans (setAt_reads [] i x z _ put).1)
      subst b
      exact fits el elem
    | cons k rest =>
      obtain ⟨c, d, old, edit, set⟩ := setAt_cons put
      have eq := Option.some.inj (has.symm.trans (setAt_reads [] i x z _ set).1)
      subst b
      have part : FitsPart σ el c (k :: rest) y := fits el elem c old
      exact part.replaced laws (each i c old) edit
  · rw [(setAt_reads q i x z _ put).2 [j] (fun h => same (List.cons_prefix_cons.mp h).1)
      (fun h => same (List.cons_prefix_cons.mp h).1.symm)] at has
    exact each j b has

/-- Apply the edit to the whole version. A projected write has a
nonempty path by `Lands`, regardless of the element's type. -/
theorem written_base (laws : StateLaws σ) {prev next : Option Held} {projected : Bool}
    (base : ReadBase σ ty (ownedOf prev) projected)
    (write : Writes.Written q (some (.owned y)) prev next)
    (plain : projected = false → FitsEdit σ ty (ownedOf prev) q y)
    (range : projected = true → ∃ i tail, q = i :: tail ∧ ∀ el, σ.element ty = some el →
      FitsEdit σ el ((ownedOf prev).bind (·.at? [i])) tail y) :
    (ownedOf next).isSome = true ∧ ReadBase σ ty (ownedOf next) projected := by
  rcases write with ⟨rfl, rfl⟩ | ⟨a, b, ne, rfl, rfl, set⟩
  · refine ⟨rfl, ?_⟩
    cases projected with
    | false =>
      intro w eq
      change some y = some w at eq
      cases eq
      exact plain rfl
    | true =>
      obtain ⟨_, _, eq, _⟩ := range rfl
      cases eq
  · refine ⟨rfl, ?_⟩
    cases projected with
    | false =>
      intro w eq
      change some b = some w at eq
      cases eq
      cases q with
      | nil => exact absurd rfl ne
      | cons i tail =>
        have fits : FitsPart σ ty a (i :: tail) y := plain rfl a rfl
        exact fits.replaced laws (base a rfl) set
    | true =>
      obtain ⟨i, tail, rfl, fits⟩ := range rfl
      exact projected_put (x := a) (z := b) (y := y) (i := i) (q := tail) laws base fits set

variable {st T : State σ} {v u : SValuation} {a b : ArrivalAt σ}
  {root old ver ref : String} {p0 p : Place} {c : Option Held} {path : SPath} {wk : WriteKind}

/-- Keep the lookup as well as the membership information in `Wrote`.
Well-formedness alone does not assert uniqueness of root keys. -/
def OthersKept (st T : State σ) (u : SValuation) (root : String) : Prop :=
  ∀ r n, r ≠ root → T.rootVer r = some n → ∃ o, st.rootVer r = some o ∧
    contentIn (evalAll σ u T) n = contentIn (evalAll σ u T) o

theorem direct_others (W : Wrote st (st.perform (.write root path wk ver)) a u root old ty p0 p q c) :
    OthersKept st (st.perform (.write root path wk ver)) u root := by
  obtain ⟨_, eq, _⟩ := write_shape (ver := ver) W.rootVer W.oldTy (path.canonical st.canon) (st.canonWrite wk)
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
    (mine : ∀ d t h x y, st.formal? root = some d →
      st.tyOf (entryVerName root) = some t → contentIn (evalAll σ u st) d.capture = some h →
      x = contentIn (evalAll σ u st) old → P root d t h (ownedOf x) →
      Writes.Written q c x y → Q root d t h (ownedOf y))
    (beside : ∀ r d t h x, r ≠ root → st.formal? r = some d →
      contentIn (evalAll σ u st) d.capture = some h → P r d t h x → Q r d t h x) :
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
    exact mine d t h _ _ was type cap rfl prop (W.mine (root, n) (mem_of_lookup _ found) rfl).2
  · obtain ⟨prev, prevRoot, keep⟩ := other r n eq found
    have same := Option.some.inj (prevRoot.symm.trans rv)
    subst prev
    rw [contentValue_eq, keep, W.same.content o (has_of_isVer (wf_rootVer well (r, o) (mem_of_lookup _ rv))),
      ← contentValue_eq]
    exact beside r d t h _ eq was cap prop

open StateProof.FollowsProof (evalAll_kept coversUnder_same)

/-- The selected physical edit at the output valuation. Its destination
and attribution still refer to the arrival before the edit. -/
structure Edit (st T : State σ) (a b : ArrivalAt σ) (u : SValuation)
    (wk : WriteKind) (root : String) (p : Place) (c : Option Held) : Prop where
  gave : WriteGives st (evalAll σ u st) c wk
  put : a.store.put p c = some b.store
  same : a.sameBut b
  attributed : attributedWrite st a root p true = true
  apart : PlaceApart st a root p
  history : historyAfter st a b p c (wk.event p) = true
  wrote : ∃ old ty p0 q, Wrote st T a u root old ty p0 p q c
  others : OthersKept st T u root

theorem edit_direct (laws : StateLaws σ) (well : st.WellFormed = true) (cover : CoversUnder σ st a v)
    (formed : (Act.write root path wk ver).formedIn st = true) (known : wk ≠ .effect)
    (taken : ActTaken σ st v a b (.write root path wk ver)) (keeps : KeepsInputs st v u)
    (after : CoversUnder σ (st.perform (.write root path wk ver)) b u) :
    ∃ p c, formalValid st a root = true ∧ Edit st (st.perform (.write root path wk ver)) a b u wk root p c := by
  obtain ⟨p, c, valid, dest, gave, put, same, attr, apart, _, hist, _⟩ := taken
  have memo := evalAll_kept (wellFormed_iff.1 well) keeps
  have place : u.place = v.place := after.2.1.trans (same.2.1.trans cover.2.1.symm)
  have cu := coversUnder_same memo (after.1.trans (same.2.2.1.trans cover.1.symm)) place cover
  obtain ⟨o, t, base, q, W⟩ := write_wrote laws well cu formed memo place dest gave (fun e => absurd e known) put
  exact ⟨p, c, valid, memo.symm ▸ gave, put, same, attr, apart, hist, ⟨o, t, base, q, W⟩, direct_others W⟩

theorem edit_through (well : st.WellFormed = true) (cover : CoversUnder σ st a v)
    (formed : (Act.through ref path wk ver).formedIn st = true) (known : wk ≠ .effect)
    (taken : ActTaken σ st v a b (.through ref path wk ver)) (keeps : KeepsInputs st v u)
    (after : CoversUnder σ (st.perform (.through ref path wk ver)) b u) :
    ∃ t : RefTarget, ∃ p c,
      (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t] ∧
      throughPlace σ st v a.store ref t path = some p ∧
      Edit st (st.perform (.through ref path wk ver)) a b u wk t.root p c := by
  obtain ⟨t, p, c, _, sel, one, _, dest, gave, put, same, attr, apart, _, hist, _⟩ := taken
  have memo := evalAll_kept (wellFormed_iff.1 well) keeps
  have place : u.place = v.place := after.2.1.trans (same.2.1.trans cover.2.1.symm)
  have took : u.took = v.took := after.1.trans (same.2.2.1.trans cover.1.symm)
  have holds : u.holds = v.holds := by
    funext cond
    unfold SValuation.holds
    rw [took]
  have cu := coversUnder_same memo took place cover
  obtain ⟨pre, post, split, no⟩ := selected_split one
  obtain ⟨o, ty, base, q, W⟩ := through_wrote well cu formed split sel no memo place holds dest gave
    (fun e => absurd e known) put
  have selected : RefTarget.selected u (evalAll σ u st) = RefTarget.selected v (evalAll σ v st) := by
    funext target
    unfold RefTarget.selected
    rw [memo, holds]
  have after_ := one
  rw [← selected] at after_
  exact ⟨t, p, c, one, dest, memo.symm ▸ gave, put, same, attr, apart, hist, ⟨o, ty, base, q, W⟩,
    through_others W well formed after_⟩

end Kernel.ReferentVersions
