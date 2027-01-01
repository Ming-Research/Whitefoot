module

public import Whitefoot.StateProof.Writes.Visible
public import Whitefoot.StateProof.Extend.Acts
public import Whitefoot.StateProof.Header.Iterations
public import Whitefoot.StateProof.Values

/-!
# A written root's new version agrees with the store (piece 2b)

A write puts a value at one place of the store and at one path of the
root's version. `address_lands` and `version_written` show that the path
leads to the place: below an ordinary or plain root it is the place's own
path, and below a range formal it starts with the element's number in the
capture (`Lands`). The new version is the old one with the value at that path
(`Written`). `Rewrite.agreement` then proves STATE-1's agreement of the root
after the write: an ordinary root's version equals the store's content, and a
formal's agrees at each of its observations, by `Writes/Observations.lean`.
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace Writes

open Growing Extend
open Iterations (FormalParts formalParts_of entry_held)
open ValueActs (intIn_eq)

variable {σ : StateSetting}

/-! ## The new content of a root -/

theorem ownedAt_eq (s : Store) (p : Place) : ownedAt s p = ownedOf (s.get? p) := by
  unfold ownedAt ownedOf
  cases s.get? p with
  | none => rfl
  | some h => cases h <;> rfl

theorem contentValue_eq (memo : List (String × Option Held)) (x : String) :
    contentValue memo x = ownedOf (contentIn memo x) := by
  unfold contentValue ownedOf
  cases contentIn memo x with
  | none => rfl
  | some h => cases h <;> rfl

theorem ownedOf_map (x : Option Owned) : ownedOf (x.map Held.owned) = x := by
  cases x <;> rfl

/-- `new` is `old` with `h` at the path `q`. -/
def Written (q : Path) (h old new : Option Held) : Prop :=
  (q = [] ∧ new = h) ∨ ∃ w w', q ≠ [] ∧ old = some (.owned w) ∧ new = some (.owned w') ∧
    w.setAt q (ownedOf h) = some w'

theorem written_unique {q : Path} {h o n n' : Option Held} (a : Written q h o n) (b : Written q h o n') : n = n' := by
  rcases a with ⟨h1, h2⟩ | ⟨w, w', h1, h2, h3, h4⟩
  · rcases b with ⟨_, h5⟩ | ⟨_, _, h5, _⟩
    · rw [h2, h5]
    · exact absurd h1 h5
  · rcases b with ⟨h5, _⟩ | ⟨x, x', _, h6, h7, h8⟩
    · exact absurd h5 h1
    · rw [h2] at h6
      cases h6
      rw [h4] at h8
      rw [h3, h7, Option.some.inj h8]

theorem written_put {q : Path} {h o n : Option Held} (a : Written q h o n) :
    Put q (ownedOf h) (ownedOf o) (ownedOf n) := by
  rcases a with ⟨h1, h2⟩ | ⟨w, w', h1, h2, h3, h4⟩
  · exact Or.inl ⟨h1, by rw [h2]⟩
  · exact Or.inr ⟨w, w', by rw [h2]; rfl, by rw [h3]; rfl, h1, h4⟩

/-- What a put below a place makes of the place's content. -/
theorem store_written {s t : Store} {r : Root} {path q : Path} {h : Option Held}
    (hw : s.put ⟨r, path ++ q⟩ h = some t) : Written q h (s.get? ⟨r, path⟩) (t.get? ⟨r, path⟩) := by
  cases q with
  | nil =>
    rw [List.append_nil] at hw
    exact Or.inl ⟨rfl, get?_put_self hw⟩
  | cons i rest =>
    cases path with
    | nil =>
      obtain ⟨x, v, v', he, hr, hx, rfl⟩ := put_part (show s.put ⟨r, i :: rest⟩ h = some t from hw)
      refine Or.inr ⟨v, v', List.cons_ne_nil _ _, hr, Store.root?_setRoot_self _ _ _, ?_⟩
      rw [he, ownedOf_map]
      exact hx
    | cons k path =>
      obtain ⟨x, v, v', he, hr, hx, rfl⟩ := put_part (show s.put ⟨r, k :: (path ++ i :: rest)⟩ h = some t from hw)
      obtain ⟨a, b, h1, h2, h3⟩ := setAt_above (k :: path) i rest v v' x hx
      refine Or.inr ⟨a, b, List.cons_ne_nil _ _, ?_, ?_, ?_⟩
      · simp only [Store.get?, hr, h1, Option.map_some]
      · simp only [Store.get?, Store.root?_setRoot_self, h2, Option.map_some]
      · rw [he, ownedOf_map]
        exact h3

/-- A put below a store root leaves an owned value there or none. -/
theorem put_owned {s t : Store} {p : Place} {h : Option Held} (hw : s.put p h = some t) (hp : p.path ≠ []) :
    h = (ownedOf h).map Held.owned := by
  obtain ⟨r, path⟩ := p
  obtain ⟨i, rest, he⟩ := List.exists_cons_of_ne_nil hp
  change path = i :: rest at he
  subst he
  obtain ⟨x, _, _, he, _⟩ := put_part hw
  rw [he, ownedOf_map]

/-! ## The path of the written place in the version -/

/-- The path `q` of the root's version leads to the place `p`: from the root's
place `p0`, or for a range formal from the captured element `q` starts with. -/
def Lands (st : State σ) (memo : List (String × Option Held)) (p0 : Place) (root : String) (p : Place)
    (q : Path) : Prop :=
  match st.projectionOf root with
  | none => p = ⟨p0.root, p0.path ++ q⟩
  | some c => ∃ b es ks i e tail, contentIn memo c = some (.range b es ks) ∧ es[i]? = some e ∧ q = i :: tail ∧
      p = ⟨e.root, e.path ++ tail⟩

theorem lands_plain {st : State σ} {memo : List (String × Option Held)} {p0 p : Place} {root : String} {q : Path}
    (hc : st.projectionOf root = none) (h : p = ⟨p0.root, p0.path ++ q⟩) : Lands st memo p0 root p q := by
  unfold Lands
  rw [hc]
  exact h

/-- The parts of an address a source gives. -/
theorem address_parts {src : RangeSource} {idx : String → Option Int} {base : Option Place} {parent cap : Option Held}
    {ty : Option σ.Ty} {version : Option Owned} {path : SPath} {p : Place} {q : Path}
    (h : src.address σ idx base parent cap ty version path = some (p, q)) :
    ∃ w, LandsFrom src.projection base parent p q ∧ version = some w ∧
      (q = [] ∨ (w.setAt q none).isSome = true) := by
  have element : src.elementAddress σ idx base parent cap ty version path = some (p, q) →
      ∃ w, LandsFrom src.projection base parent p q ∧ version = some w ∧
        (q = [] ∨ (w.setAt q none).isSome = true) := by
    clear h
    intro h
    cases path with
    | nil => simp [RangeSource.elementAddress] at h
    | cons s rest =>
      cases s with
      | field _ => simp [RangeSource.elementAddress] at h
      | payload _ _ => simp [RangeSource.elementAddress] at h
      | index x =>
        cases hz : idx x with
        | none => simp [RangeSource.elementAddress, hz] at h
        | some z =>
          by_cases h0 : 0 ≤ z
          · cases cap with
            | none => simp [RangeSource.elementAddress, hz, guard] at h
            | some c =>
              cases hd : derefStep c (.index z.toNat) with
              | none => simp [RangeSource.elementAddress, hz, h0, guard, hd] at h
              | some o =>
                cases o with
                | inr _ => simp [RangeSource.elementAddress, hz, h0, guard, hd] at h
                | inl p0 =>
                  cases hr : src.versionPath base parent p0 with
                  | none => simp [RangeSource.elementAddress, hz, h0, guard, hd, hr] at h
                  | some q0 =>
                    cases he : (ty.bind σ.referent).bind σ.element with
                    | none => simp [RangeSource.elementAddress, hz, h0, guard, hd, he] at h
                    | some el =>
                      cases version with
                      | none => simp [RangeSource.elementAddress, hz, h0, guard, hd, he] at h
                      | some w =>
                        cases rest with
                        | nil =>
                          cases hg : (w.setAt q0 none).isSome with
                          | false =>
                            simp [RangeSource.elementAddress, hz, h0, guard, hd, hr, he, hg, option_failure] at h
                          | true =>
                            have h' : some (p0, q0) = some (p, q) := by
                              simpa [RangeSource.elementAddress, hz, h0, guard, hd, hr, he, hg] using h
                            cases h'
                            exact ⟨w, versionPath_lands hr, rfl, Or.inr hg⟩
                        | cons s' rest =>
                          cases hc : w.at? q0 with
                          | none => simp [RangeSource.elementAddress, hz, h0, guard, hd, hr, he, hc] at h
                          | some child =>
                            cases hw : walkPath σ idx child el (s' :: rest) with
                            | none => simp [RangeSource.elementAddress, hz, h0, guard, hd, hr, he, hc, hw] at h
                            | some r =>
                              obtain ⟨tail, t⟩ := r
                              have h' : some ((⟨p0.root, p0.path ++ tail⟩ : Place), q0 ++ tail) = some (p, q) := by
                                simpa [RangeSource.elementAddress, hz, h0, guard, hd, hr, he, hc, hw] using h
                              cases h'
                              exact ⟨w, (versionPath_lands hr).append tail, rfl,
                                Or.inr (setAt_below hc (walk_part (s' :: rest) child el tail t (List.cons_ne_nil _ _) hw))⟩
          · simp [RangeSource.elementAddress, hz, h0, guard, option_failure] at h
  unfold RangeSource.address at h
  split at h
  · next p1 ks =>
    unfold RangeSource.placeAddress at h
    obtain ⟨q1, hq, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨el, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨w, hv, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · obtain ⟨_, hg, h⟩ := Option.bind_eq_some_iff.1 h
      have hg' := of_guard_some hg
      cases h
      refine ⟨w, versionPath_lands hq, hv, ?_⟩
      rcases (Bool.or_eq_true _ _).mp hg' with hn | hn
      · exact Or.inl (List.isEmpty_iff.1 hn)
      · exact Or.inr hn
    · next hne =>
      obtain ⟨child, hc, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨tail, t⟩, hw, h⟩ := Option.bind_eq_some_iff.1 h
      cases h
      refine ⟨w, (versionPath_lands hq).append tail, hv, Or.inr (setAt_below hc (walk_part path child el tail t ?_ hw))⟩
      intro hnil
      rw [hnil] at hne
      exact hne rfl
  · exact element h

theorem rangeAddress_lands {st : State σ} {v : SValuation} {root ref : String} {path : SPath} {p p0 : Place}
    {q : Path} (hp0 : v.place root = some p0)
    (h : rangeAddress σ st v (st.rangeSource root ref) path = some (p, q)) :
    Lands st (evalAll σ v st) p0 root p q := by
  obtain ⟨_, hs, _⟩ := address_parts (rangeAddress_spec h).1
  have hproj : (st.rangeSource root ref).projection = st.projectionOf root := rfl
  rw [hproj] at hs
  unfold Lands
  cases hc : st.projectionOf root with
  | none =>
    rw [hc] at hs
    obtain ⟨b, hb, hz⟩ := hs
    have hb' : v.place root = some b := hb
    rw [hp0] at hb'
    cases hb'
    exact hz
  | some c =>
    rw [hc] at hs
    obtain ⟨b, es, ks, i, e, tail, hpar, hi, hq, hp⟩ := hs
    have hpar' : (some c).bind (contentIn (evalAll σ v st)) = some (.range b es ks) := hpar
    exact ⟨b, es, ks, i, e, tail, hpar', hi, hq, hp⟩

/-! ## The content of a written version -/

/-- `S` under `u` gives each node of `st` the content and type it has under
`v`. -/
structure Same (st S : State σ) (v u : SValuation) : Prop where
  content : ∀ y, st.has y = true → contentIn (evalAll σ u S) y = contentIn (evalAll σ v st) y
  types : ∀ y, st.has y = true → S.tyOf y = st.tyOf y
  isVer : ∀ y, st.isVer y = true → S.isVer y = true
  place : u.place = v.place

theorem Same.value {st S : State σ} {v u : SValuation} (C : Same st S v u) {y : String} (h : st.has y = true) :
    contentValue (evalAll σ u S) y = contentValue (evalAll σ v st) y := by
  rw [contentValue_eq, contentValue_eq, C.content y h]

theorem Same.index {st S : State σ} {v u : SValuation} (C : Same st S v u) {y : String} (h : st.has y = true) :
    contentIndex (evalAll σ u S) y = contentIndex (evalAll σ v st) y := by
  unfold contentIndex
  rw [C.value h]

/-- What a write leaves at its place, as the version's node reads it. -/
def Leaves (u : SValuation) (memo : List (String × Option Held)) (name : String) (h : Option Held) :
    WriteKind → Prop
  | .value x => h = contentIn memo x ∧ h.isSome = true
  | .effect => u.own name = h
  | .consumed => h = none

/-- The locations of a reference name what it holds in the current version of
the root. -/
theorem heldWithin_at {st : State σ} {v : SValuation} {t : RefTarget} {ref ver : String}
    (h : heldWithin σ st v t ref = true) (hr : st.rootVer t.root = some ver) :
    (st.writeSource (st.locationsOf t) t.root ref).within σ (v.place t.root)
      ((st.rangeSource t.root ref).projection.bind (contentIn (evalAll σ v st)))
      (contentIn (evalAll σ v st) (st.rangeSource t.root ref).ref) (st.tyOf (st.rangeSource t.root ref).ref)
      (st.tyOf ver) (contentValue (evalAll σ v st) ver) = true := by
  dsimp only [heldWithin] at h
  replace h := (Bool.and_eq_true_iff.1 h).2
  rw [hr] at h
  exact h

/-- The machine and version use the same packing rule at a terminal
sparse slot. A write under the slot needs no such hypothesis. -/
theorem backed_fits {w : Owned} {s s' : Store} {p : Place} {q : Path} {h : Option Held}
    (backed : slotBacked (some w) s p q = true) (put : s.put p h = some s')
    (at_ : (w.setAt q none).isSome = true) : (w.setAt q (ownedOf h)).isSome = true := by
  refine setAt_fits at_ ?_
  rintro pre i slots rfl parent
  unfold slotBacked at backed
  simp only [Option.bind_some, List.dropLast_concat, parent, List.getLast?_concat] at backed
  obtain ⟨index, backed⟩ := Bool.and_eq_true_iff.1 backed
  obtain ⟨root, path⟩ := p
  cases path with
  | nil => cases (show some i = none from eq_of_beq index)
  | cons k tail =>
    obtain ⟨x, v, v', eq, old, written, _⟩ := put_part put
    obtain ⟨before, j, last⟩ := snoc_of_ne (List.cons_ne_nil k tail)
    simp only [old, last, List.dropLast_concat] at backed
    simp only [last, List.getLast?_concat] at index
    rw [last] at written
    obtain ⟨c, there, can⟩ := (setAt_isSome before v j x).1 (Option.isSome_iff_exists.2 ⟨v', written⟩)
    rw [there] at backed
    cases c <;> try contradiction
    case keyed actual =>
      have same : i = j := Option.some.inj (eq_of_beq index)
      have numbers : slots.numbers = actual.numbers := of_decide_eq_true backed
      rw [numbers, same, eq, ownedOf_map]
      simpa only [Owned.setAt, List.isEmpty_nil, ↓reduceIte, Sparse.set?, Option.isSome_map] using can

theorem slots_written {st S : State σ} {v u : SValuation} (C : Same st S v u) {name old root ref : String}
    {path : SPath} {wk : WriteKind} {ty : σ.Ty} {p : Place} {q : Path} {h : Option Held} {locs : List HeaderLoc}
    (hr : st.rootVer root = some old) (hold : st.has old = true)
    (href : ∀ y ∈ (st.rangeSource root ref).ref :: (st.rangeSource root ref).projection.toList, st.has y = true)
    (hpath : ∀ x ∈ path.subscripts, st.has x = true) (hh : Leaves u (evalAll σ u S) name h wk)
    (ha : rangeAddress σ st v (st.rangeSource root ref) path = some (p, q))
    (backed : st.projectionOf root ≠ some (st.canon ref) →
      ∃ s s', slotBacked (contentValue (evalAll σ v st) old) s p q = true ∧ s.put p h = some s')
    (hin : RangeSource.within { st.rangeSource root ref with locs } σ (v.place root)
      ((st.rangeSource root ref).projection.bind (contentIn (evalAll σ v st)))
      (contentIn (evalAll σ v st) (st.rangeSource root ref).ref) (st.tyOf (st.rangeSource root ref).ref)
      (st.tyOf old) (contentValue (evalAll σ v st) old) = true) :
    Written q h (contentIn (evalAll σ v st) old) (nodeContent σ u (evalAll σ u S) S.tyOf
      ⟨name, .ver (.slots old { st.rangeSource root ref with locs } path wk), ty⟩) := by
  obtain ⟨haddr, hpart⟩ := rangeAddress_spec ha
  obtain ⟨w, _, hw, hset⟩ := address_parts haddr
  rw [hw] at hpart
  have hw' : contentValue (evalAll σ v st) old = some w := by
    have h1 : (st.rootVer root).bind (contentValue (evalAll σ v st)) = some w := hw
    rw [hr] at h1
    exact h1
  have hold' : contentValue (evalAll σ u S) old = some w := (C.value hold).trans hw'
  have hrefh : st.has (st.rangeSource root ref).ref = true := href _ List.mem_cons_self
  have ha' : (st.rangeSource root ref).address σ (contentIndex (evalAll σ u S)) (u.place (st.rangeSource root ref).root)
      ((st.rangeSource root ref).projection.bind (contentIn (evalAll σ u S)))
      (contentIn (evalAll σ u S) (st.rangeSource root ref).ref) (S.tyOf (st.rangeSource root ref).ref) (some w) path =
        some (p, q) := by
    rw [address_congr (idx := contentIndex (evalAll σ u S)) (idx' := contentIndex (evalAll σ v st)) _ _ _ _ _ _ path
      fun x hx => C.index (hpath x hx), C.place, C.content _ hrefh, C.types _ hrefh,
      parent_congr (memo := evalAll σ u S) (memo' := evalAll σ v st) _
        fun x hx => C.content x (href x (List.mem_cons_of_mem _ hx)), ← hw]
    exact haddr
  have hpar : (st.rangeSource root ref).projection.bind (contentIn (evalAll σ u S)) =
      (st.rangeSource root ref).projection.bind (contentIn (evalAll σ v st)) :=
    parent_congr (memo := evalAll σ u S) (memo' := evalAll σ v st) _
      fun x hx => C.content x (href x (List.mem_cons_of_mem _ hx))
  rw [← C.content _ hrefh, ← C.types _ hrefh, ← C.types _ hold, ← hpar, hw', ← C.place] at hin
  have taken : nodeContent σ u (evalAll σ u S) S.tyOf
      ⟨name, .ver (.slots old { st.rangeSource root ref with locs } path wk), ty⟩ =
      if q.isEmpty then
        match wk with
        | .consumed => none
        | .value x => contentIn (evalAll σ u S) x
        | .effect => u.own name
      else (w.setAt q (match wk with
        | .consumed => none
        | .value x => contentValue (evalAll σ u S) x
        | .effect => ownedOf (u.own name))).map Held.owned := by
    show (if RangeSource.within { st.rangeSource root ref with locs } σ (u.place root)
        ((st.rangeSource root ref).projection.bind (contentIn (evalAll σ u S)))
        (contentIn (evalAll σ u S) (st.rangeSource root ref).ref) (S.tyOf (st.rangeSource root ref).ref)
        (S.tyOf old) (contentValue (evalAll σ u S) old) = true then _ else none) = _
    rw [hold', ite_eq_left hin]
    show ((st.rangeSource root ref).address σ (contentIndex (evalAll σ u S)) (u.place (st.rangeSource root ref).root)
      ((st.rangeSource root ref).projection.bind (contentIn (evalAll σ u S)))
      (contentIn (evalAll σ u S) (st.rangeSource root ref).ref) (S.tyOf (st.rangeSource root ref).ref) (some w)
        path).bind _ = _
    rw [ha']
    cases wk <;>
      (show (if q.isEmpty = true then _ else (w.writeAt q _).map Held.owned) = _
       rw [writeAt_eq])
  rw [taken]
  by_cases hq : q = []
  · subst hq
    refine Or.inl ⟨rfl, ?_⟩
    cases wk with
    | value x =>
      simp only [List.isEmpty_nil, ↓reduceIte]
      exact hh.1.symm
    | effect =>
      simp only [List.isEmpty_nil, ↓reduceIte]
      exact show u.own name = h from hh
    | consumed =>
      simp only [List.isEmpty_nil, ↓reduceIte]
      exact (show h = none from hh).symm
  have hqe : q.isEmpty = false := by
    cases q with
    | nil => exact absurd rfl hq
    | cons _ _ => rfl
  have fits : (w.setAt q (ownedOf h)).isSome = true := by
    rw [Option.any_some] at hpart
    rcases Bool.or_eq_true_iff.1 hpart with plain | entry
    · exact setAt_any plain (hset.resolve_left hq) _
    have diff : (st.projectionOf root != some (st.canon ref)) = true := (Bool.and_eq_true_iff.1 entry).1
    obtain ⟨s, s', actual, put⟩ := backed (by simpa using diff)
    rw [hw'] at actual
    exact backed_fits actual put (hset.resolve_left hq)
  obtain ⟨w', hs⟩ := Option.isSome_iff_exists.1 fits
  refine Or.inr ⟨w, w', hq, contentValue_some hw', ?_, hs⟩
  have key : ∀ y, y = ownedOf h → (w.setAt q y).map Held.owned = some (.owned w') := by
    rintro _ rfl
    rw [hs]
    rfl
  cases wk with
  | value x =>
    simp only [hqe, Bool.false_eq_true, ↓reduceIte]
    exact key _ ((contentValue_eq _ _).trans
      (congrArg ownedOf hh.1.symm))
  | effect =>
    simp only [hqe, Bool.false_eq_true, ↓reduceIte]
    exact key _ (congrArg ownedOf (show u.own name = h from hh))
  | consumed =>
    simp only [hqe, Bool.false_eq_true, ↓reduceIte]
    exact key _ (congrArg ownedOf (show h = none from hh).symm)

/-- The version a write of a path of a root makes holds the written content
at the path that leads to the place. -/
theorem version_written {st S : State σ} {v u : SValuation} (hw : st.WellFormed = true) (C : Same st S v u)
    {name old root : String} {path : SPath} {wk : WriteKind} {ty t : σ.Ty} {p p0 : Place} {h : Option Held}
    {s s' : Store} (hp0 : v.place root = some p0) (hr : st.rootVer root = some old) (ht : st.tyOf old = some t)
    (hpath : ∀ x ∈ path.subscripts, st.has x = true) (hh : Leaves u (evalAll σ u S) name h wk)
    (hput : s.put p h = some s') (hp : placeAtPath σ st v root path = some p) :
    ∃ q, Lands st (evalAll σ v st) p0 root p q ∧ Written q h (contentIn (evalAll σ v st) old)
      (nodeContent σ u (evalAll σ u S) S.tyOf ⟨name, .ver (st.writeVersion root old path wk), ty⟩) := by
  have hold : st.has old = true := has_of_tyOf ht
  unfold placeAtPath at hp
  rw [hp0, hr] at hp
  dsimp only at hp
  unfold State.writeVersion
  cases hc : st.projectionOf root with
  | some c =>
    rw [hc] at hp
    dsimp only at hp ⊢
    obtain ⟨⟨p', q⟩, ha, hpp⟩ := Option.map_eq_some_iff.1 hp
    change p' = p at hpp
    subst hpp
    have hcap : st.has c = true := by
      unfold State.projectionOf at hc
      cases hf : st.formal? root with
      | none => rw [hf] at hc; cases hc
      | some d =>
        rw [hf] at hc
        cases hm : d.mode with
        | none => simp [hm, guard, option_failure] at hc
        | some _ =>
          have hdc : d.capture = c := by simpa [hm, guard] using hc
          rw [← hdc]
          exact has_of_isVal (wf_known hw (root, d) (known_of_formal hf)).2
    have href : ∀ y ∈ (st.rangeSource root c).ref :: (st.rangeSource root c).projection.toList, st.has y = true :=
      rangeSource_has (wellFormed_iff.1 hw) root (by rw [canon_of_has hw hcap]; exact hcap)
    exact ⟨q, rangeAddress_lands hp0 ha, slots_written (locs := []) C hr hold href hpath hh ha
      (fun diff => absurd (hc.trans (congrArg some (canon_of_has hw hcap).symm)) diff) rfl⟩
  | none =>
    rw [hc] at hp
    dsimp only at hp ⊢
    cases path with
    | nil =>
      have hp' : p0 = p := Option.some.inj hp
      subst hp'
      refine ⟨[], lands_plain hc (by rw [List.append_nil]), Or.inl ⟨rfl, ?_⟩⟩
      · cases wk with
        | value x => exact hh.1.symm
        | effect => exact hh
        | consumed => exact (show h = none from hh).symm
    | cons st0 rest =>
      have hpc : (match contentIn (evalAll σ v st) old, st.tyOf old with
        | some (.owned w), some ty =>
          (walkPath σ (intIn (evalAll σ v st)) w ty (st0 :: rest)).bind fun (q, _) =>
            if w.partAt q then some (⟨p0.root, p0.path ++ q⟩ : Place) else none
        | _, _ => none) = some p := hp
      rw [ht, intIn_eq] at hpc
      cases hcon : contentIn (evalAll σ v st) old with
      | none => rw [hcon] at hpc; simp at hpc
      | some c =>
        rw [hcon] at hpc
        cases c with
        | ref _ _ => simp at hpc
        | range _ _ _ => simp at hpc
        | owned w =>
          dsimp only at hpc
          obtain ⟨⟨q, t'⟩, hwalk, hpq⟩ := Option.bind_eq_some_iff.1 hpc
          have hpq' : w.partAt q = true ∧ (⟨p0.root, p0.path ++ q⟩ : Place) = p := by
            dsimp only at hpq
            split at hpq
            · next hg => exact ⟨hg, Option.some.inj hpq⟩
            · cases hpq
          obtain ⟨hpart, hpq'⟩ := hpq'
          subst hpq'
          have hset := setAt_any hpart (walk_part (st0 :: rest) w t q t' (List.cons_ne_nil _ _) hwalk)
          obtain ⟨w', hs⟩ := Option.isSome_iff_exists.1 (hset (ownedOf h))
          have hq : q ≠ [] := by
            intro he
            rw [he] at hs
            cases w <;> simp [Owned.setAt] at hs
          have hown := put_owned hput (by simp [hq])
          refine ⟨q, lands_plain hc rfl, Or.inr ⟨w, w', hq, rfl, ?_, hs⟩⟩
          have hold' : contentValue (evalAll σ u S) old = some w :=
            (C.value hold).trans (contentValue_of hcon)
          have hty' : S.tyOf old = some t := (C.types old hold).trans ht
          have hwalk' : walkPath σ (contentIndex (evalAll σ u S)) w t (st0 :: rest) = some (q, t') := by
            rw [walkPath_congr (idx' := contentIndex (evalAll σ v st)) w t _ fun x hx => C.index (hpath x hx)]
            exact hwalk
          have hemp : (st0 :: rest).isEmpty = false := rfl
          have key : ∀ y : Option Held, y = h → (match some (q, t'), y with
              | some (p, _), some (.owned y) => (w.writeAt p (some y)).map Held.owned
              | some (p, _), none => (w.writeAt p none).map Held.owned
              | _, _ => none) = some (.owned w') := by
            intro y hy
            rw [hy]
            clear hy hh hput
            generalize ownedOf h = z at hown hs
            subst hown
            cases z with
            | none => exact congrArg (Option.map Held.owned) hs
            | some z => exact congrArg (Option.map Held.owned) hs
          cases wk with
          | value x =>
            simp only [nodeContent, hold', hty', hwalk', hemp, Bool.false_eq_true, ite_false]
            obtain ⟨hh, hh2⟩ := hh
            rw [← hh]
            obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.1 hh2
            have hk := key (some y) rfl
            cases y with
            | owned y => exact hk
            | ref _ _ => cases hk
            | range _ _ _ => cases hk
          | effect =>
            simp only [nodeContent, hold', hty', hwalk', hemp, Bool.false_eq_true, ite_false]
            exact key _ hh
          | consumed =>
            simp only [nodeContent, hold', hty', hwalk', hemp, Bool.false_eq_true, ite_false]
            exact key none (show h = none from hh).symm

/-! ## The row a write is under -/

theorem region_unmeasured {r : RowRegion} (h : r.measured = false) (eval : Term → Option Int) :
    ∀ m, ObservationStep.measure m ∉ r.region eval := by
  have hsteps : ∀ (path : SPath) m, ObservationStep.measure m ∉ path.map (fun s => match s with
      | .field f => ObservationStep.field f
      | .payload v f => .payload v f
      | .index x => ((eval (.name x)).map ObservationStep.index).getD .missing) := by
    intro path m hm
    obtain ⟨s, _, hs⟩ := List.mem_map.1 hm
    cases s with
    | field _ => simp at hs
    | payload _ _ => simp at hs
    | index x => cases he : eval (.name x) <;> simp [he] at hs
  intro m hm
  unfold RowRegion.region at hm
  dsimp only at hm
  rcases List.mem_append.1 hm with h1 | h1
  · rcases List.mem_append.1 h1 with h2 | h2
    · exact hsteps _ m h2
    · unfold RowRegion.measured at h
      revert h h2
      cases r.selection <;> intro h h2 <;> first
        | exact absurd h2 List.not_mem_nil
        | (simp at h; done)
        | (simp at h2; done)
  · exact hsteps _ m h1

/-- Whether a captured reference's value is a range. -/
def isRange : Held → Bool
  | .range .. => true
  | _ => false

/-- A step's write below a formal lies at or below a part that one of the
formal's observations ends at. -/
theorem attributed_part {st : State σ} {a : ArrivalAt σ} {memo : List (String × Option Held)} {root old : String}
    {d : FormalReads} {c : Held} {ty : σ.Ty} {p : Place} (hf : st.formal? root = some d)
    (hcap : a.capture d = some c) (hr : st.rootVer root = some old) (ht : st.tyOf old = some ty)
    (hidx : frozenIndex st a.entry (a.inputs d) d = frozenIndex st a.entry memo d)
    (hmode : isRange c = d.mode.isSome)
    (h : attributedWrite st a root p true = true) :
    ∃ o ∈ d.regions σ (frozenIndex st a.entry memo d) false, (∀ m, ObservationStep.measure m ∉ o) ∧
      ∃ part ∈ observePath σ (fun x => frozenIndex st a.entry memo d (.name x)) o [] ty
          (captureContents a.store c) d.mode.isSome,
        part.support = false ∧ part.typed = true ∧ ∃ z, physicalObservation c part = some z ∧ z.covers p = true := by
  unfold attributedWrite at h
  simp only [hf, hcap, hr, Option.bind_some, ht, hidx, ite_true] at h
  obtain ⟨row, hrow, h1⟩ := List.any_eq_true.1 h
  rw [Bool.and_eq_true] at h1
  obtain ⟨hm, h2⟩ := h1
  have hm' : row.measured = false := by simpa using hm
  cases hpl : row.places σ (fun x => frozenIndex st a.entry memo d (.name x)) ty c (captureContents a.store c) with
  | none => rw [hpl] at h2; simp at h2
  | some ps =>
    rw [hpl] at h2
    obtain ⟨z, hz, hcov⟩ := List.any_eq_true.1 (show ps.any (fun q => q.covers p) = true from h2)
    have hpl' : ((guard ((row.parts σ (fun x => frozenIndex st a.entry memo d (.name x)) ty
        (captureContents a.store c) d.mode.isSome).all (fun part => part.typed && part.backed) = true) :
          Option Unit).bind fun _ => ((row.parts σ (fun x => frozenIndex st a.entry memo d (.name x)) ty
        (captureContents a.store c) d.mode.isSome).filter fun part => !part.support).mapM (physicalObservation c)) =
          some ps := by
      rw [← hmode]
      exact hpl
    obtain ⟨_, hg, hmap⟩ := Option.bind_eq_some_iff.1 hpl'
    have hall := of_guard_some hg
    obtain ⟨part, hpart, hphys⟩ := Extend.mapM_mem _ hmap z hz
    obtain ⟨hin, hsup⟩ := List.mem_filter.1 hpart
    have htyped := List.all_eq_true.1 hall part hin
    rw [Bool.and_eq_true] at htyped
    refine ⟨row.region (frozenIndex st a.entry memo d), ?_, region_unmeasured hm' _, part, hin, by simpa using hsup,
      htyped.1, z, hphys, hcov⟩
    unfold FormalReads.regions
    dsimp only
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨row, ?_, rfl⟩))
    exact List.mem_append_right _ hrow

theorem placesApart_get : ∀ {es : List Place}, placesApart es = true → ∀ {i j : Nat} {a b : Place}, es[i]? = some a →
    es[j]? = some b → i ≠ j → a.overlaps b = false
  | [], _, _, _, _, _, h, _, _ => by simp at h
  | e :: es, h, i, j, a, b, ha, hb, hne => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1
      (show (es.all (fun q => !e.overlaps q) && placesApart es) = true from h)
    have hhead : ∀ q ∈ es, e.overlaps q = false := fun q hq => by simpa using List.all_eq_true.1 h1 q hq
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ j =>
        have ha' : e = a := by simpa using ha
        rw [← ha']
        exact hhead b (List.mem_of_getElem? (by simpa using hb))
    | succ i =>
      cases j with
      | zero =>
        have hb' : e = b := by simpa using hb
        rw [← hb', overlaps_comm]
        exact hhead a (List.mem_of_getElem? (by simpa using ha))
      | succ j =>
        exact placesApart_get h2 (by simpa using ha) (by simpa using hb) fun he => hne (by rw [he])

/-! ## The agreement of the written root -/

/-- One root's write: the state `S` after it, whose version `new` of the root
is `old` with `h` at `q`, and the arrival `a'` whose store has `h` at the
place `p` that `q` leads to. -/
structure Rewrite (st S : State σ) (a a' : ArrivalAt σ) (v u : SValuation) (root old new : String) (ty : σ.Ty)
    (p0 p : Place) (q : Path) (h : Option Held) : Prop where
  same : Same st S v u
  entries : ∀ x, S.has (entryVerName x) = true → st.has (entryVerName x) = true
  known : S.known = st.known
  names : S.names = st.names
  covers : CoversUnder σ st a v
  rooted : st.formalsRooted = true
  rootVer : st.rootVer root = some old
  oldTy : st.tyOf old = some ty
  newRoot : (root, new) ∈ S.roots
  newVer : S.isVer new = true
  newTy : S.tyOf new = some ty
  entry : a'.entry = a.entry
  places : a'.place = a.place
  put : a.store.put p h = some a'.store
  attributed : attributedWrite st a root p true = true
  typed : StoreTyped σ S a'
  place : a.place root = some p0
  lands : Lands st (evalAll σ v st) p0 root p q
  written : Written q h (contentIn (evalAll σ v st) old) (contentIn (evalAll σ u S) new)

/-- The parameters a formal's observations read hold at entry what the entry
store holds at their places. -/
theorem parameters_held {st : State σ} {a : ArrivalAt σ} {v : SValuation} (hc : CoversUnder σ st a v)
    (hr : st.formalsRooted = true) {r ver : String} (hm : (r, ver) ∈ st.roots) {d : FormalReads}
    (hf : st.formal? r = some d) : ∀ x ∈ d.parameter :: d.params, st.has (entryVerName x) = true ∧
      (a.place x).bind a.entry.get? = contentIn (evalAll σ v st) (entryVerName x) := by
  intro x hx
  have h1 := List.all_eq_true.1 (show st.roots.all _ = true from hr) (r, ver) hm
  dsimp only at h1
  rw [hf] at h1
  have h2 := List.all_eq_true.1 (show (d.parameter :: d.params).all _ = true from h1) x hx
  simp only [Bool.and_eq_true] at h2
  obtain ⟨xv, h3⟩ := Option.isSome_iff_exists.1 h2.1.1
  exact ⟨h2.2, (entry_held hc (mem_of_lookup _ h3) (Option.isNone_iff_eq_none.1 h2.1.2) h2.2).symm⟩

theorem capture_mode {ty : σ.Ty} {mode : Option RangeMode} {s : Store} {p : Place} {c : Held}
    (h : captureTyped σ ty mode s p c = true) :
    isRange c = mode.isSome := by
  cases c with
  | owned _ => cases h
  | ref _ _ =>
    simp only [captureTyped, Bool.and_eq_true] at h
    cases mode with
    | none => rfl
    | some _ => exact nomatch h.1.1
  | range _ _ _ =>
    simp only [captureTyped, Bool.and_eq_true] at h
    exact h.1.1.1.1.symm

theorem Rewrite.ordinary {st S : State σ} {a a' : ArrivalAt σ} {v u : SValuation} {root old new : String} {ty : σ.Ty}
    {p0 p : Place} {q : Path} {h : Option Held} (R : Rewrite st S a a' v u root old new ty p0 p q h)
    (hf : st.formal? root = none) : RootAgreement S (evalAll σ u S) a'.entry a'.store root new p0 := by
  obtain ⟨p1, hp1, hag⟩ := R.covers.2.2.2.1 (root, old) (mem_of_lookup _ R.rootVer)
  have hp1' : a.place root = some p1 := hp1
  rw [R.place] at hp1'
  cases hp1'
  have hf' : S.formal? root = none := (formal?_of_eq R.known R.names root).trans hf
  unfold RootAgreement at hag ⊢
  rw [hf] at hag
  rw [hf']
  dsimp only at hag ⊢
  obtain ⟨h1, _, h3⟩ := hag
  have hproj : st.projectionOf root = none := by
    unfold State.projectionOf
    rw [hf]
    rfl
  have hl := R.lands
  unfold Lands at hl
  rw [hproj] at hl
  dsimp only at hl
  have hput := R.put
  rw [hl] at hput
  have hst : Written q h (a.store.get? p0) (a'.store.get? p0) := store_written hput
  have hnew : a'.store.get? p0 = contentIn (evalAll σ u S) new := by
    refine written_unique hst ?_
    rw [h1]
    exact R.written
  refine ⟨hnew, fun h' ty' hg ht => ?_, fun hh => ?_⟩
  · exact typed_of_storeTyped R.typed R.newRoot hf' (by rw [R.places]; exact R.place) hg ht
  · have hh' := R.entries root hh
    obtain ⟨h4, h5⟩ := h3 hh'
    rw [R.entry, R.same.content _ hh', R.same.types _ hh']
    exact ⟨h4, h5⟩

theorem Rewrite.formal (laws : StateLaws σ) {st S : State σ} {a a' : ArrivalAt σ} {v u : SValuation}
    {root old new : String} {ty : σ.Ty} {p0 p : Place} {q : Path} {h : Option Held} (hw : st.WellFormed = true)
    (R : Rewrite st S a a' v u root old new ty p0 p q h) {d : FormalReads} (hf : st.formal? root = some d) :
    RootAgreement S (evalAll σ u S) a'.entry a'.store root new p0 := by
  have hmem := mem_of_lookup _ R.rootVer
  obtain ⟨p1, hp1, hag⟩ := R.covers.2.2.2.1 (root, old) hmem
  have hp1' : a.place root = some p1 := hp1
  rw [R.place] at hp1'
  cases hp1'
  have hf' : S.formal? root = some d := (formal?_of_eq R.known R.names root).trans hf
  unfold RootAgreement at hag ⊢
  rw [hf] at hag
  rw [hf']
  dsimp only at hag ⊢
  obtain ⟨c, ty', F⟩ := formalParts_of laws hag
  have hty : ty' = ty := Option.some.inj (F.verTy.symm.trans R.oldTy)
  rw [hty] at F
  have hpar := parameters_held R.covers R.rooted hmem hf
  have hcap : a.capture d = some c := (hpar d.parameter List.mem_cons_self).2.trans F.parameter
  have hmode := capture_mode F.held
  obtain ⟨hent, hcapv⟩ := wf_known hw (root, d) (known_of_formal hf)
  have hentH : st.has (entryVerName root) = true := has_of_isVer hent
  have hcapH : st.has d.capture = true := has_of_isVal hcapv
  have hidx : frozenIndex st a.entry (a.inputs d) d = frozenIndex st a.entry (evalAll σ v st) d :=
    frozenIndex_eq (st := st) (st' := st) (d := d) a.entry fun x hx => ⟨rfl,
      StateProof.inputs_content (fun y hy => (hpar y (List.mem_cons_of_mem _ hy)).2) x hx⟩
  have hidxS : frozenIndex S a.entry (evalAll σ u S) d = frozenIndex st a.entry (evalAll σ v st) d :=
    frozenIndex_eq (st := S) (st' := st) (d := d) a.entry fun x hx =>
      ⟨R.same.types _ (hpar x (List.mem_cons_of_mem _ hx)).1, R.same.content _ (hpar x (List.mem_cons_of_mem _ hx)).1⟩
  have hobsS : ∀ w, observedEach S d (evalAll σ u S) a.entry ty w = observedEach st d (evalAll σ v st) a.entry ty w :=
    fun w => by simp only [observedEach, hidxS]
  have checked : ordinaryParents (captureContents a'.store c)
      (observedEach S d (evalAll σ u S) a'.entry ty (captureContents a'.store c)) = true ∧
      (observed S d (evalAll σ u S) a'.entry ty (captureContents a'.store c)).all (·.typed) = true := by
    have h1 := List.all_eq_true.1 (show S.roots.all _ = true from R.typed) (root, new) R.newRoot
    have hcap' : a'.capture d = some c := by
      unfold ArrivalAt.capture at hcap ⊢
      rw [R.places, R.entry]
      exact hcap
    have hin' : a'.inputs d = a.inputs d := by
      unfold ArrivalAt.inputs
      rw [R.places, R.entry]
    simp only [hf', hcap', R.newTy, Bool.and_eq_true] at h1
    rw [hin', R.entry] at h1
    have hidx' : frozenIndex S a.entry (a.inputs d) d = frozenIndex st a.entry (evalAll σ v st) d := by
      rw [← hidx]
      exact frozenIndex_eq (st := S) (st' := st) (d := d) a.entry fun x hx =>
        ⟨R.same.types _ (hpar x (List.mem_cons_of_mem _ hx)).1, rfl⟩
    unfold observed at h1 ⊢
    rw [R.entry, hobsS]
    simp only [observedEach, hidx'] at h1
    exact h1.2
  have hafter : ∀ ps ∈ observedEach S d (evalAll σ u S) a'.entry ty (captureContents a'.store c),
      ∀ part ∈ ps, part.typed = true :=
    fun ps hps part hp => List.all_eq_true.1 checked.2 part (List.mem_flatten.2 ⟨ps, hps, hp⟩)
  have oldClear : ∀ o ∈ d.regions σ (frozenIndex st a.entry (evalAll σ v st) d) false,
      ∀ x ∈ observePath σ (fun x => frozenIndex st a.entry (evalAll σ v st) d (.name x)) o [] ty
        (contentValue (evalAll σ v st) old) d.mode.isSome,
        (contentValue (evalAll σ v st) old).all (·.unmapped x.path) = true :=
    fun o ho => ordinaryParents_iff.mp F.versionParents _ (List.mem_map_of_mem ho)
  have newClear : ∀ o ∈ d.regions σ (frozenIndex st a.entry (evalAll σ v st) d) false,
      ∀ x ∈ observePath σ (fun x => frozenIndex st a.entry (evalAll σ v st) d (.name x)) o [] ty
        (captureContents a'.store c) d.mode.isSome, (captureContents a'.store c).all (·.unmapped x.path) = true := by
    have actual := checked.1
    rw [R.entry, hobsS] at actual
    exact fun o ho => ordinaryParents_iff.mp actual _ (List.mem_map_of_mem ho)
  have hregion : ∀ o ∈ d.regions σ (frozenIndex st a.entry (evalAll σ v st) d) false,
      ∀ part ∈ observePath σ (fun x => frozenIndex st a.entry (evalAll σ v st) d (.name x)) o [] ty
        (captureContents a'.store c) d.mode.isSome, part.typed = true := by
    rw [R.entry, hobsS] at hafter
    exact fun o ho => hafter _ (List.mem_map_of_mem ho)
  -- What the write makes of the two contents: their observations stay equal,
  -- and a referent that is no range has a content in both or in neither, in
  -- its type's range.
  have hcontents : (∀ b es ks, c = .range b es ks →
        ∃ w, contentValue (evalAll σ u S) new = some w ∧ w.partCount = es.length) ∧
      (∀ o ∈ d.regions σ (frozenIndex st a.entry (evalAll σ v st) d) false,
        observePath σ (fun x => frozenIndex st a.entry (evalAll σ v st) d (.name x)) o [] ty
            (captureContents a'.store c) d.mode.isSome =
          observePath σ (fun x => frozenIndex st a.entry (evalAll σ v st) d (.name x)) o [] ty
            (contentValue (evalAll σ u S) new) d.mode.isSome ∧
          ∀ x ∈ observePath σ (fun x => frozenIndex st a.entry (evalAll σ v st) d (.name x)) o [] ty
            (contentValue (evalAll σ u S) new) d.mode.isSome,
            (contentValue (evalAll σ u S) new).all (·.unmapped x.path) = true) ∧
      ((∀ b es ks, c ≠ .range b es ks) → (contentValue (evalAll σ u S) new).isSome = (captureContents a'.store c).isSome ∧
        (contentValue (evalAll σ u S) new).all (fun w => inTypeRange σ (.owned w) ty) = true ∧
        (captureContents a'.store c).all (fun w => inTypeRange σ (.owned w) ty) = true) := by
    obtain ⟨o0, ho0, hno, part, hpart, hsup, htyped, z, hz, hcov⟩ :=
      attributed_part hf hcap R.rootVer R.oldTy hidx hmode R.attributed
    have hagree : ∀ o ∈ d.regions σ (frozenIndex st a.entry (evalAll σ v st) d) false,
        observePath σ (fun x => frozenIndex st a.entry (evalAll σ v st) d (.name x)) o [] ty
            (captureContents a.store c) d.mode.isSome =
          observePath σ (fun x => frozenIndex st a.entry (evalAll σ v st) d (.name x)) o [] ty
            (contentValue (evalAll σ v st) old) d.mode.isSome :=
      fun o ho => (region_agrees ho F.agree F.typed).1
    have hl := R.lands
    unfold Lands at hl
    rw [projection_of_formal hf] at hl
    cases hmo : d.mode with
    | none =>
      rw [hmo] at hl hpart hmode hagree oldClear newClear
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hl
      cases c with
      | range _ _ _ => exact nomatch hmode
      | owned _ => exact nomatch F.held
      | ref b ks =>
        have hb : p0 = b := by
          have h1 := F.held
          simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at h1
          exact h1.1.2
        subst hb
        obtain ⟨r, hr, hreach, hval, hroot⟩ := observe_terminal _ o0 [] ty _ hno part hpart hsup
        have hpart' := hpart
        rw [hagree o0 ho0] at hpart'
        obtain ⟨r', hr', hreachV, hval', _⟩ := observe_terminal _ o0 [] ty _ hno part hpart' hsup
        rw [List.nil_append] at hr hr'
        have hrr : r' = r := hr'.symm.trans hr
        rw [hrr] at hval' hreachV
        have ancestor := oldClear o0 ho0 part hpart'
        rw [hr] at ancestor
        have hpre : r <+: q := by
          have h1 : (⟨p0.root, p0.path ++ part.path⟩ : Place) = z := Option.some.inj hz
          rw [← h1, hl, hr] at hcov
          exact (List.prefix_append_right_inj p0.path).1 (covers_iff.1 hcov).2
        have hput := R.put
        rw [hl] at hput
        have p1 : Put q (ownedOf h) (ownedOf (a.store.get? p0)) (ownedOf (a'.store.get? p0)) :=
          written_put (store_written hput)
        have p2 := written_put R.written
        have e1 : captureContents a.store (.ref p0 ks) = ownedOf (a.store.get? p0) := ownedAt_eq _ _
        have e2 : captureContents a'.store (.ref p0 ks) = ownedOf (a'.store.get? p0) := ownedAt_eq _ _
        rw [contentValue_eq] at hval'
        rw [e1] at hreach hval
        refine ⟨fun _ _ _ he => (nomatch he), fun o ho => ?_, fun _ => ?_⟩
        · have hag' := hagree o ho
          have clear := oldClear o ho
          have after := newClear o ho
          rw [contentValue_eq] at hag' hreachV clear ancestor ⊢
          rw [e1] at hag'
          rw [e2] at after ⊢
          have equal := observe_set laws hreach hpre (hval.symm.trans hval') p1 p2 _ o [] hag'
          refine ⟨equal, ?_⟩
          rw [Option.isSome_none, equal] at after
          exact version_clear laws hreachV hpre (hval'.symm.trans hval) p2 p1 ancestor _ o clear after
        · have hne0 : observedEach st d (evalAll σ v st) a.entry ty (captureContents a.store (.ref p0 ks)) ≠ [] := by
            intro h0
            unfold observedEach at h0
            dsimp only at h0
            rw [List.map_eq_nil_iff] at h0
            rw [h0] at ho0
            cases ho0
          obtain ⟨_, hv0, hc0⟩ := F.plain (fun _ _ _ h => nomatch h) hne0
          rw [contentValue_eq] at hv0 ⊢
          rw [e1] at hc0
          rw [e2]
          rcases p1 with ⟨hq, h1⟩ | ⟨x, x', h1, h2, hq, h3⟩
          · -- The write is of the whole referent, which a row then observes.
            have h2 : ownedOf (contentIn (evalAll σ u S) new) = ownedOf (a'.store.get? p0) := by
              rcases p2 with ⟨_, h2⟩ | ⟨_, _, _, _, h2, _⟩
              · exact h2.trans h1.symm
              · exact absurd hq h2
            have ho00 : o0 = [] := hroot (List.prefix_nil.1 (by rw [hq] at hpre; exact hpre))
            have h4 : ∀ part ∈ observePath σ (fun x => frozenIndex st a.entry (evalAll σ v st) d (.name x)) o0 [] ty
                (captureContents a'.store (.ref p0 ks)) false, part.typed = true := by
              have h := hregion o0 ho0
              rw [hmo] at h
              exact h
            rw [ho00, observe_nil, e2] at h4
            have h5 : (ownedOf (a'.store.get? p0)).all (fun x => typedHeld σ (.owned x) ty) = true :=
              h4 _ List.mem_cons_self
            have h6 : (ownedOf (a'.store.get? p0)).all (fun w => inTypeRange σ (.owned w) ty) = true := by
              cases hx : ownedOf (a'.store.get? p0) with
              | none => rfl
              | some x =>
                rw [hx] at h5
                exact inTypeRange_of_typedHeld h5
            rw [h2]
            exact ⟨rfl, h6, h6⟩
          · rcases p2 with ⟨h4, _⟩ | ⟨y, y', g1, g2, _, g3⟩
            · exact absurd h4 hq
            rw [g1] at hv0
            rw [h1] at hc0
            rw [g2, h2]
            obtain ⟨i, rest, he⟩ := List.exists_cons_of_ne_nil hq
            rw [he] at h3 g3
            have t1 := setAt_tag h3
            have t3 := setAt_tag g3
            exact ⟨rfl, (inRange_tag ty t3).symm.trans hv0, (inRange_tag ty t1).symm.trans hc0⟩
    | some mode =>
      rw [hmo] at hl hpart hmode hagree oldClear newClear
      simp only [Option.isSome_some, ↓reduceIte] at hl hpart hagree
      cases c with
      | ref _ _ => exact nomatch hmode
      | owned _ => exact nomatch hmode
      | range b es ks =>
        obtain ⟨b', es', ks', i, e, tail, hrange, hi, rfl, hpe⟩ := hl
        rw [F.capture] at hrange
        cases hrange
        have hheld := F.held
        simp only [captureTyped, Bool.and_eq_true] at hheld
        have hapart := hheld.1.1.2
        obtain ⟨w, hv, hcount⟩ := F.count b es ks rfl
        cases hel : σ.element ty with
        | none => rw [hel] at hheld; exact nomatch hheld.2
        | some el =>
          rcases R.written with ⟨h1, _⟩ | ⟨w1, w', _, hw1, hw2, hset⟩
          · cases h1
          have hww : w1 = w := by
            have h1 := contentValue_of hw1
            rw [hv] at h1
            exact (Option.some.inj h1).symm
          rw [hww] at hset
          have hnewv := contentValue_of hw2
          refine ⟨fun b1 es1 ks1 he => ?_, fun o ho => ?_, fun hnr => absurd rfl (hnr b es ks)⟩
          · cases he
            exact ⟨w', hnewv, (setAt_shape hset).2.symm.trans hcount⟩
          have hpart1 : part ∈ observePath σ _ o0 [] ty (some (projectRange a.store es)) true := hpart
          have hpart2 := hpart
          rw [hagree o0 ho0, hv] at hpart2
          obtain ⟨n, r, hr, hreach, hval⟩ := range_terminal laws _ hel _ o0 hno part hpart1 hsup
          obtain ⟨n', r', hr', hreachV, hval'⟩ := range_terminal laws _ hel _ o0 hno part hpart2 hsup
          rw [hr] at hr'
          obtain ⟨hnn, hrr⟩ := List.cons.inj hr'
          rw [← hnn, ← hrr] at hval' hreachV
          -- The row's element is the one written.
          have hz' : (es[n]?).map (fun p => (⟨p.root, p.path ++ r⟩ : Place)) = some z := by
            unfold physicalObservation at hz
            rw [hr] at hz
            exact hz
          obtain ⟨en, hen, rfl⟩ := Option.map_eq_some_iff.1 hz'
          have hcovn : en.covers p = true := by
            obtain ⟨h1, h2⟩ := covers_iff.1 hcov
            exact covers_iff.2 ⟨h1, (List.prefix_append en.path r).trans h2⟩
          have hcove : e.covers p = true := by
            rw [hpe]
            exact covers_append e tail
          have hni : n = i := by
            by_cases hni : n = i
            · exact hni
            · have h1 := apart_of_covers (placesApart_get hapart hen hi hni) hcovn
              unfold Place.overlaps at h1
              rw [hcove, Bool.true_or] at h1
              cases h1
          rw [hni] at hen hreach hval hval' hreachV hr
          rw [hv] at oldClear
          have ancestor := oldClear o0 ho0 part hpart2
          rw [hr] at ancestor
          rw [hi] at hen
          have hee : e = en := Option.some.inj hen
          rw [← hee] at hcov
          have hpre : r <+: tail := by
            rw [hpe] at hcov
            exact (List.prefix_append_right_inj e.path).1 (covers_iff.1 hcov).2
          have hput := R.put
          rw [hpe] at hput
          have hcA : captureContents a.store (.range b es ks) = some (projectRange a.store es) := rfl
          have hcA' : captureContents a'.store (.range b es ks) = some (projectRange a'.store es) := rfl
          have hatA : (projectRange a.store es).at? [i] = ownedOf (a.store.get? e) := by
            rw [projectRange_get, hi, Option.bind_some, ownedAt_eq]
          have hatA' : (projectRange a'.store es).at? [i] = ownedOf (a'.store.get? e) := by
            rw [projectRange_get, hi, Option.bind_some, ownedAt_eq]
          have S1 : Slots i (projectRange a.store es) (projectRange a'.store es) := by
            refine ⟨by rw [projectRange_count, projectRange_count], rfl, fun j hj => ?_⟩
            refine projectRange_put_apart hput es j [] fun e' he' => ?_
            rw [List.append_nil]
            rw [overlaps_comm]
            exact apart_of_covers (placesApart_get hapart hi he' fun h => hj h.symm) (covers_append e tail)
          have hag' := hagree o ho
          rw [hcA, hv] at hag'
          rw [hcA', hnewv]
          have hreach' : Reach σ (ownedOf (a.store.get? e)) el r := by
            rw [← hatA]
            exact hreach
          have p2 : Put tail (ownedOf h) (w.at? [i]) (w'.at? [i]) :=
            put_child (t := [i]) (List.cons_ne_nil _ _) hset
          rw [hatA] at hval
          have p1 := written_put (store_written hput)
          have equal := observe_range_set laws hel (by rw [projectRange_count, hcount]) S1 (slots_of_setAt hset)
            (fun i' o' base' hch => by
              rw [hatA] at hch
              rw [hatA']
              exact observe_set laws hreach' hpre (hval.symm.trans hval') p1 p2 i' o' base' hch) _ o [] hag'
          refine ⟨equal, ?_⟩
          have after := newClear o ho
          rw [hcA', Option.isSome_some, equal] at after
          refine projected_clear laws hel (A := projectRange a'.store es) hreachV hpre hset ?_
            ancestor _ o (oldClear o ho) after
          have same := put_equal_below hpre (hval'.symm.trans hval) p2 p1
          rw [← hatA', ← rel_at?_append, ← rel_at?_append] at same
          exact same
  refine FormalParts.agreement laws (c := c) (ty := ty)
    ⟨?_, ?_, R.newTy, ?_, R.newVer, ?_, ?_, ?_, hcontents.1, fun hnr _ => hcontents.2.2 hnr, ?_, ?_, checked.1, ?_⟩
  · rw [R.same.content _ hcapH]
    exact F.capture
  · rw [R.same.types _ hentH]
    exact F.entryTy
  · exact R.same.isVer _ hent
  · rw [R.same.content _ (hpar d.parameter List.mem_cons_self).1]
    exact F.parameter
  · rw [R.entry]
    exact F.held
  · rw [R.entry, R.same.value hentH]
    exact F.snapshot
  · exact hafter
  · rw [R.entry, hobsS, hobsS]
    exact List.map_congr_left fun o ho => (hcontents.2.1 o ho).1
  · rw [R.entry, hobsS, ordinaryParents_iff]
    intro ps hps
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hps
    exact (hcontents.2.1 o ho).2

/-- STATE-1's agreement of the root a write changes, after the write. -/
theorem Rewrite.agreement (laws : StateLaws σ) {st S : State σ} {a a' : ArrivalAt σ} {v u : SValuation}
    {root old new : String} {ty : σ.Ty} {p0 p : Place} {q : Path} {h : Option Held} (hw : st.WellFormed = true)
    (R : Rewrite st S a a' v u root old new ty p0 p q h) :
    RootAgreement S (evalAll σ u S) a'.entry a'.store root new p0 := by
  cases hf : st.formal? root with
  | none => exact R.ordinary hf
  | some d => exact R.formal laws hw hf

end Writes
end StateProof
end Kernel
