module

public import Whitefoot.DescribeProof.SavedPlaces.Part
public import Whitefoot.DescribeProof.HeldReferences.Typed
public import Whitefoot.StateProof.Header.Windows
public import Whitefoot.StateProof.Header.WrittenPlaces

/-!
# One path in the store and in a version [REF-1]

A new reference is formed by a walk in the store and by another in the version of
its root. The two contents can differ below a parameter, so the walks are compared
by their steps: along the same symbolic path from the same type they have as many
indices and end at one type (`tags_same`). A walk of a typed value goes through no
map (`StateLaws.parts_unmapped`), so each index it takes is of a sequence that is
long enough.
-/

@[expose] public section


namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.Growing StateProof.HeaderPlaces StateProof.NamedPlaces StateProof.SavedInput HeldReferences

variable {σ : StateSetting} {S : State σ} {v : SValuation} {a : ArrivalAt σ}

/-! ## Walks go through sequences -/

theorem clear_join {w u : Owned} {p q : Path} (above : w.unmapped p = true) (at_ : w.at? p = some u)
    (below : u.unmapped q = true) : w.unmapped (p ++ q) = true := by
  refine unmapped_iff.2 fun x r eq ne m held => ?_
  rcases List.append_eq_append_iff.1 eq with ⟨s, rfl, rest⟩ | ⟨s, rfl, rest⟩
  · rw [rel_at?_append, at_, Option.bind_some] at held
    exact unmapped_iff.1 below s r rest ne m held
  · cases s with
    | nil =>
      rw [List.append_nil] at at_
      obtain rfl := Option.some.inj (at_.symm.trans held)
      exact unmapped_iff.1 below [] r (by rw [rest]; rfl) ne m (Writes.at_nil _)
    | cons i s => exact unmapped_iff.1 above x (i :: s) rfl (List.cons_ne_nil _ _) m held

theorem step_clear (laws : StateLaws σ) {w : Owned} {ty el : σ.Ty} {s : ObservationStep} {p : Path}
    (typed : σ.typed w ty = true) (part : s.part σ w ty = some (p, el)) : w.unmapped p = true := by
  obtain ⟨plain, slots⟩ := laws.parts_unmapped ty w typed
  cases s with
  | field f =>
    obtain ⟨e, _, eq⟩ := Option.map_eq_some_iff.1 (show (σ.field ty f).map _ = some (p, el) from part)
    cases eq
    exact WindowChanges.unmapped_one plain _
  | payload vn f =>
    simp only [ObservationStep.part] at part
    split at part
    · split at part
      · cases part
        exact WindowChanges.unmapped_one plain _
      · cases part
    · cases part
  | index z =>
    simp only [ObservationStep.part] at part
    split at part
    · next element _ =>
      cases part
      exact slots _ _ element
    · cases part
  | _ => cases part

theorem walk_clear (laws : StateLaws σ) {idx : String → Option Int} : ∀ (path : SPath) (w : Owned) (ty el : σ.Ty)
    (q : Path), σ.typed w ty = true → walkPath σ idx w ty path = some (q, el) → w.unmapped q = true
  | [], w, ty, el, q, _, walk => by
    rw [walkPath] at walk
    cases walk
    exact unmapped_nil w
  | s :: path, w, ty, el, q, typed, walk => by
    obtain ⟨o, tp, e, step, part, rest⟩ := Writes.walk_uncons walk
    have clear := step_clear laws typed part
    rcases rest with ⟨c, r, at_, more, rfl⟩ | ⟨_, rfl, _⟩
    · have one : walkPath σ idx w ty [s] = some (tp, e) := by
        rw [ReferencesSelect.walk_cons, step, Option.bind_some, part, Option.bind_some]
        simp only [at_, walkPath, Option.map_some, List.append_nil]
      exact clear_join clear at_ (walk_clear laws path c e el r (laws.parts idx w ty [s] tp e c typed one at_) more)
    · exact clear

/-- What an address asks of a write there: each index is one of the sequence it
is taken of. -/
theorem stands_of_set : ∀ (q : Path) {w z : Owned} {y : Option Owned}, w.setAt q y = some z →
    w.unmapped q = true → Stands (some w) q
  | [], _, _, _, _, _ => stands_nil _
  | [i], w, z, y, put, clear => by
    cases w with
    | agg hp t ps =>
      simp only [Owned.setAt, List.isEmpty_nil, ↓reduceIte] at put
      obtain ⟨_, set, _⟩ := Option.map_eq_some_iff.1 put
      exact stands_part (w := .agg hp t ps) ((set?_isSome ps i y).1 (by rw [set]; rfl))
    | keyed m => exact absurd (Writes.at_nil _) (unmapped_iff.1 clear [] [i] rfl (List.cons_ne_nil _ _) m)
    | _ => simp [Owned.setAt] at put
  | i :: k :: ks, w, z, y, put, clear => by
    obtain ⟨c, c', at_, more, _⟩ := setAt_cons put
    exact stands_at (p := [i]) (q := k :: ks) clear at_ (stands_of_set (k :: ks) more)

theorem reaches_of_stands {o : Option Owned} {q : Path} (h : Stands o q) : ReachesIn o q := by
  rintro r i ⟨s, eq⟩
  exact h r i s (eq.symm.trans (List.append_assoc r [i] s))

/-! ## Steps along one path -/

theorem tags_type {projected : Bool} {ty t : σ.Ty} {P : SPath} {s : Tagged} (h : TagSteps σ projected ty P s t) :
    pathTy σ ty P = some t := by
  induction h with
  | here => rfl
  | field part _ ih =>
    rw [pathTy, part]
    exact ih
  | payload _ part _ _ ih =>
    rw [pathTy, part]
    exact ih
  | index element _ _ ih =>
    rw [pathTy, element]
    exact ih

theorem tags_same {projected : Bool} {ty t : σ.Ty} {P : SPath} {s : Tagged} (h : TagSteps σ projected ty P s t) :
    ∀ {s' : Tagged} {t' : σ.Ty}, TagSteps σ projected ty P s' t' → s.length = s'.length ∧ t = t' := by
  induction h with
  | here =>
    intro _ _ other
    cases other
    exact ⟨rfl, rfl⟩
  | field part _ ih =>
    intro _ _ other
    cases other with
    | field part' rest =>
      cases part.symm.trans part'
      obtain ⟨len, type⟩ := ih rest
      exact ⟨congrArg (· + 1) len, type⟩
  | payload _ part _ _ ih =>
    intro _ _ other
    cases other with
    | payload _ part' _ rest =>
      cases part.symm.trans part'
      obtain ⟨len, type⟩ := ih rest
      exact ⟨congrArg (· + 1) len, type⟩
  | index element slots _ ih =>
    intro _ _ other
    cases other with
    | index element' slots' rest =>
      cases element.symm.trans element'
      obtain ⟨len, type⟩ := ih rest
      have front := congrArg List.length (slots.trans slots'.symm)
      simp only [List.length_map] at front
      refine ⟨?_, type⟩
      simp only [List.length_append, List.length_cons]
      omega

theorem tagsTo_length (o : Option Owned) (p : Path) : (tagsTo o p).length = p.length := by
  have h := congrArg List.length (tagsTo_numbers p o)
  rwa [List.length_map] at h

/-- Steps from one place along `C` and then `rest` reach the place `q ++ r`, and
another content has `r` along `rest`. So `C` ends at `q`, and `rest` goes from
there to `r` here too. -/
theorem below_of_steps {w : Owned} {o : Option Owned} {el0 el t e : σ.Ty} {C rest : SPath} {q0 tail q r : Path}
    (steps : TagSteps σ false el0 (C ++ rest) (tagsTo (w.at? q0) tail) t) (start : pathTy σ el0 C = some el)
    (eq : q0 ++ tail = q ++ r) (other : (r, e) ∈ wildParts σ false o el rest) (stands : Stands (some w) (q ++ r)) :
    (r, e) ∈ wildParts σ false (w.at? q) el rest ∧ Stands (w.at? q) r := by
  obtain ⟨s1, s2, t1, cut, first, second⟩ := TagSteps.split C steps
  have start : t1 = el := Option.some.inj ((tags_type first).symm.trans start)
  rw [Bool.false_and, start] at second
  obtain ⟨x, y, rfl, rfl, rfl⟩ := tags_split cut
  have there : TagSteps σ false el rest (tagsTo o r) e := wildParts_tags rest false o el (r, e) other
  obtain ⟨len, type⟩ := tags_same second there
  rw [tagsTo_length, tagsTo_length] at len
  rw [← List.append_assoc] at eq
  obtain ⟨front, back⟩ := List.append_inj' eq len
  rw [← rel_at?_append, front, back, type] at second
  have below : Stands (w.at? q) r := stands.below
  exact ⟨tags_wildParts second _ _ rfl (reaches_of_stands below), below⟩

/-- A path with no step ends where it starts in every content. -/
theorem walk_end {o o' : Option Owned} {f f' : Bool} {el e : σ.Ty} {r : Path} (h : (r, e) ∈ wildParts σ f o el []) :
    (r, e) ∈ wildParts σ f' o' el [] ∧ Stands o' r := by
  rw [wildParts, List.mem_singleton] at h
  cases h
  exact ⟨by simp [wildParts], stands_nil _⟩

/-! ## The walk in the store -/

private theorem under_part (laws : StateLaws σ) {s : Store} {idx : String → Option Int} {z p : Place} {el : σ.Ty}
    {tail : SPath}
    (sel : (if tail.isEmpty then some z else (ownedAt s z).bind fun w => (walkPath σ idx w el tail).bind fun x =>
      some (⟨z.root, z.path ++ x.1⟩ : Place)) = some p)
    (there : ∃ w, ownedAt s z = some w ∧ σ.typed w el = true) :
    ∃ r e, p = z.below r ∧ pathTy σ el tail = some e ∧ (r, e) ∈ wildParts σ false (ownedAt s z) el tail ∧
      Stands (ownedAt s z) r := by
  obtain ⟨w, at_, typed⟩ := there
  cases empty : tail.isEmpty with
  | true =>
    rw [empty, ite_eq_left rfl] at sel
    obtain rfl := Option.some.inj sel
    obtain rfl := List.isEmpty_iff.1 empty
    exact ⟨[], el, (PlacesSeen.below_nil z).symm, rfl, by simp [wildParts], stands_nil _⟩
  | false =>
    rw [empty, ite_eq_right Bool.false_ne_true, at_, Option.bind_some] at sel
    obtain ⟨⟨r, e⟩, walk, eq⟩ := Option.bind_eq_some_iff.1 sel
    obtain rfl := Option.some.inj eq
    obtain ⟨along, stands⟩ := walk_named walk (walk_clear laws tail w el e r typed walk)
    rw [at_]
    exact ⟨r, e, rfl, Writes.walk_type walk, along, stands⟩

/-- How a path below a held reference starts: at the place held, or with the offset
of one of the elements of a run. -/
abbrev StartsAt (g : Held) (way : SPath) : Prop :=
  match g with
  | .range .. => ∃ i, way = [.index i]
  | _ => way = []

/-- The type of the places held, of a reference to values of a type. -/
abbrev heldType (σ : StateSetting) (ty : σ.Ty) (g : Held) : Option σ.Ty :=
  match g with
  | .range .. => σ.element ty
  | _ => some ty

/-- The place a path selects through a reference is one below a place held, along
the rest of the path. -/
theorem store_part (laws : StateLaws σ) {s : Store} {idx : String → Option Int} {ty0 : σ.Ty} {g : Held} {path : SPath}
    {p : Place} (sel : selectedPlace σ s idx ty0 g path = some p) (there : ReferentThere σ s ty0 g) :
    ∃ p0 ∈ heldPlaces g, ∃ way rest r el e, p = p0.below r ∧ path = way ++ rest ∧ StartsAt g way ∧
      heldType σ ty0 g = some el ∧ pathTy σ ty0 way = some el ∧ pathTy σ ty0 path = some e ∧
      (r, e) ∈ wildParts σ false (ownedAt s p0) el rest ∧ Stands (ownedAt s p0) r := by
  obtain ⟨w, cap, there⟩ := there
  cases g with
  | owned x => exact nomatch (show (none : Option Owned) = some w from cap)
  | ref z ks =>
    have at_ : ownedAt s z = some w := cap
    obtain ⟨r, e, eq, type, along, stands⟩ := under_part laws (tail := path) (z := z) (p := p) sel
      ⟨w, at_, (Bool.and_eq_true_iff.1 there).2⟩
    exact ⟨z, List.mem_singleton.2 rfl, [], path, r, ty0, e, eq, rfl, rfl, rfl, rfl, type, along, stands⟩
  | range b es ks =>
    obtain ⟨_, _, el, element, each⟩ := there
    cases path with
    | nil => exact nomatch (show (none : Option Place) = some p from sel)
    | cons st rest =>
      cases st with
      | field f => exact nomatch (show (none : Option Place) = some p from sel)
      | payload vn f => exact nomatch (show (none : Option Place) = some p from sel)
      | index i =>
        obtain ⟨z, _, sel⟩ := Option.bind_eq_some_iff.1 (show (idx i).bind _ = some p from sel)
        obtain ⟨_, _, sel⟩ := Option.bind_eq_some_iff.1 sel
        obtain ⟨el', element', sel⟩ := Option.bind_eq_some_iff.1 sel
        obtain rfl := Option.some.inj (element.symm.trans element')
        cases slot : es[z.toNat]? with
        | none =>
          simp only [derefStep, slot, Option.map_none] at sel
          cases sel
        | some p0 =>
          simp only [derefStep, slot, Option.map_some] at sel
          obtain ⟨c, at_, typed⟩ := each p0 (List.mem_of_getElem? slot)
          obtain ⟨r, e, eq, type, along, stands⟩ := under_part laws (tail := rest) (z := p0) (p := p) sel
            ⟨c, at_, (Bool.and_eq_true_iff.1 typed).2⟩
          refine ⟨p0, List.mem_of_getElem? slot, [.index i], rest, r, el, e, eq, rfl,
            (show ∃ j, [SStep.index i] = [.index j] from ⟨i, rfl⟩), element, ?_, ?_, along, stands⟩
          · show (σ.element ty0).bind _ = some el
            rw [element]
            rfl
          · show (σ.element ty0).bind _ = some e
            rw [element]
            exact type

/-- A path that selects a place through a run has a first step. -/
theorem selected_starts {s : Store} {idx : String → Option Int} {ty : σ.Ty} {g : Held} {way : SPath} {p : Place}
    (sel : selectedPlace σ s idx ty g way = some p) : way = [] → ∀ b es ks, g ≠ .range b es ks := by
  rintro rfl b es ks rfl
  exact nomatch (show (none : Option Place) = some p from sel)

/-! ## The walk in the version -/

/-- A physical place has one path from its root in a version. -/
theorem lands_path {projection : Option String} {base : Option Place} {parent : Option Held} {p : Place} {q q' : Path}
    (apart : StateProof.SavedInput.Apart projection parent) (one : LandsFrom projection base parent p q)
    (two : LandsFrom projection base parent p q') : q = q' :=
  Option.some.inj ((path_of_lands (src := ⟨"", "", projection, []⟩) apart one).symm.trans
    (path_of_lands (src := ⟨"", "", projection, []⟩) apart two))

/-- The entry capture of a projected root refers to a value of the type its
versions have. -/
theorem capture_type (laws : StateLaws σ) (wf : S.WellFormed = true) (cover : CoversUnder σ S a v) {root c ev : String}
    (proj : S.projectionOf root = some c) (ver : S.rootVer root = some ev) :
    S.canon c = c ∧ (S.tyOf c).bind σ.referent = S.tyOf ev := by
  obtain ⟨d, formal, _, rfl⟩ := projection_formal proj
  have mem := known_of_formal formal
  refine ⟨canon_of_has wf (has_of_isVal (wf_known wf (root, d) mem).2), ?_⟩
  obtain ⟨p, _, agree⟩ := cover.2.2.2.1 (root, ev) (mem_of_lookup _ ver)
  dsimp only at agree
  unfold RootAgreement at agree
  rw [formal] at agree
  dsimp only at agree
  obtain ⟨_, t, parts⟩ := Iterations.formalParts_of laws agree
  unfold State.WellFormed at wf
  simp only [Bool.and_eq_true] at wf
  have here := List.all_eq_true.1 wf.2.2.2.2 (root, d) mem
  simp only [Bool.and_eq_true] at here
  obtain ⟨ty, typed, same⟩ := (Option.any_eq_true _ _).1 here.2
  exact typed.trans ((sameTy_some laws same).symm.trans (parts.entryTy.trans parts.verTy.symm))

/-- The place an address gives in a version, compared with the walk in the store.
`way` is the part of the path the parent `g` was itself taken along. -/
theorem address_walk (laws : StateLaws σ) (cover : CoversUnder σ S a v) {root x ev : String} {way rest : SPath}
    {p p0 : Place} {q1 q r : Path} {g : Held} {sourceTy el e : σ.Ty} {o : Option Owned} {y : Owned}
    (addr : rangeAddress σ S v (S.rangeSource root x) (way ++ rest) = some (p, q1))
    (content : contentIn (evalAll σ v S) (S.canon x) = some g) (refers : (S.tyOf (S.canon x)).bind σ.referent = some sourceTy)
    (typed : pathTy σ sourceTy way = some el) (starts : way = [] → ∀ b es ks, g ≠ .range b es ks)
    (ver : S.rootVer root = some ev) (value : contentValue (evalAll σ v S) ev = some y)
    (lands : LandsFrom (S.projectionOf root) (v.place root) ((S.projectionOf root).bind (contentIn (evalAll σ v S))) p0 q)
    (eq : p = p0.below r) (other : (r, e) ∈ wildParts σ false o el rest) :
    (r, e) ∈ wildParts σ false (y.at? q) el rest ∧ Stands (y.at? q) r := by
  obtain ⟨at_, part⟩ := rangeAddress_spec addr
  have at_ : (S.rangeSource root x).address σ (contentIndex (evalAll σ v S)) (v.place root)
      ((S.projectionOf root).bind (contentIn (evalAll σ v S))) (contentIn (evalAll σ v S) (S.canon x))
      (S.tyOf (S.canon x)) ((S.rootVer root).bind (contentValue (evalAll σ v S))) (way ++ rest) = some (p, q1) := at_
  have part : ((S.rootVer root).bind (contentValue (evalAll σ v S))).any (·.partAt q1) = true := part
  rw [content, ver, Option.bind_some, value] at at_
  rw [ver, Option.bind_some, value] at part
  have clear : y.unmapped q1 = true := partAt_unmapped (show y.partAt q1 = true from part)
  obtain ⟨y', landed, same, put⟩ := Writes.address_parts at_
  obtain rfl := Option.some.inj same
  have stands : Stands (some y) q1 := by
    rcases put with rfl | put
    · exact stands_nil _
    · obtain ⟨z, put⟩ := Option.isSome_iff_exists.1 put
      exact stands_of_set _ put clear
  have both : q1 = q ++ r := by
    refine lands_path (capture_apart laws cover ver) landed ?_
    rw [eq]
    exact lands.append r
  rw [both] at stands
  rcases address_steps at_ with ⟨_, _, el0, q0, tail, t, _, refers', _, cut, steps⟩ |
    ⟨_, _, _, _, arr, el0, _, _, _, q0, tail, t, same, _, path, refers', element, _, cut, steps⟩
  · rw [Option.some.inj (refers'.symm.trans refers)] at steps
    exact below_of_steps steps typed (cut.symm.trans both) other stands
  · rw [Option.some.inj (refers'.symm.trans refers)] at element
    cases way with
    | nil => exact absurd (Option.some.inj same) (starts rfl _ _ _)
    | cons s way =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj path
      have typed : (σ.element sourceTy).bind (fun x => pathTy σ x way) = some el := typed
      rw [element] at typed
      exact below_of_steps steps typed (cut.symm.trans both) other stands

/-- The same for a path from an ordinary root, which no capture relates to the
version. -/
theorem root_walk {root ev : String} {way rest : SPath} {p p0 : Place} {q r : Path} {baseTy el e : σ.Ty} {o : Option Owned}
    {y : Owned} (proj : S.projectionOf root = none) (at_ : placeAtPath σ S v root (way ++ rest) = some p)
    (some_ : rest ≠ []) (type : S.tyOf ev = some baseTy) (typed : pathTy σ baseTy way = some el)
    (ver : S.rootVer root = some ev) (value : contentValue (evalAll σ v S) ev = some y)
    (lands : LandsFrom (S.projectionOf root) (v.place root) ((S.projectionOf root).bind (contentIn (evalAll σ v S))) p0 q)
    (eq : p = p0.below r) (other : (r, e) ∈ wildParts σ false o el rest) :
    (r, e) ∈ wildParts σ false (y.at? q) el rest ∧ Stands (y.at? q) r := by
  rw [proj] at lands
  obtain ⟨b, place, rfl⟩ := lands
  have content : contentIn (evalAll σ v S) ev = some (.owned y) := by
    rw [Writes.contentValue_eq] at value
    cases held : contentIn (evalAll σ v S) ev with
    | none => rw [held] at value; cases value
    | some g =>
      rw [held] at value
      cases g with
      | owned z => cases value; rfl
      | _ => cases value
  have ne : (way ++ rest).isEmpty = false := by
    cases way with
    | nil =>
      cases rest with
      | nil => exact absurd rfl some_
      | cons _ _ => rfl
    | cons _ _ => rfl
  unfold placeAtPath at at_
  simp only [place, ver, proj, ne, content, type, Bool.false_eq_true, ↓reduceIte] at at_
  obtain ⟨⟨q1, t⟩, walk, at_⟩ := Option.bind_eq_some_iff.1 at_
  dsimp only at at_
  split at at_
  · next part =>
    obtain rfl := Option.some.inj at_
    have paths : b.path ++ q1 = b.path ++ q ++ r := congrArg Place.path eq
    rw [List.append_assoc] at paths
    have both : q1 = q ++ r := List.append_cancel_left paths
    have stands := walk_stands _ _ _ walk (partAt_unmapped part)
    rw [both] at stands
    have steps := walkPath_tags _ _ _ walk
    rw [← Writes.at_nil y] at steps
    exact below_of_steps (q0 := []) steps typed both other stands
  · cases at_

end Kernel.DescribeProof.SavedPlaces
