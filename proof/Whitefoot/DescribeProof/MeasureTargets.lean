import Whitefoot.DescribeProof.ReferentVersions.VersionEdits
import Whitefoot.StateProof.Header.Names

/-!
# The typed path of a write through a captured reference

A reference that is no plain place, such as an element of a run or one a
loop's header saved, has locations. A write through it asks that one of
them names the captured place in the content of the root's version. Such a
name is a sequence of typed steps in that content, with the variants it
holds, so the path in the version is typed from the version alone.
-/

namespace Kernel.StateProof

open HeaderPlaces Writes Growing ReferentVersions DescribeProof.ReferencesSelect

variable {σ : StateSetting}

private def tagsOf (o : Option Owned) : Path → Option Nat :=
  fun p => (o.bind fun w => w.at? p).bind Owned.tag?

private theorem tagsOf_nil (o : Option Owned) : tagsOf o [] = o.bind Owned.tag? := by
  cases o with
  | none => rfl
  | some w => simp [tagsOf, Owned.at?]

private theorem tagsOf_below (o : Option Owned) (t : Path) :
    (fun r => tagsOf o (t ++ r)) = tagsOf (o.bind fun w => w.at? t) := by
  funext r
  unfold tagsOf
  rw [bind_at_append]

/-- The parts a pattern names are led to by steps of the type, through the
variants the content holds. -/
theorem wild_leads : ∀ (P : SPath) (o : Option Owned) (ty : σ.Ty) (x : Path × σ.Ty),
    x ∈ wildParts σ false o ty P →
      TypeLeads σ (fun p => (o.bind fun w => w.at? p).bind Owned.tag?) ty x.1 x.2
  | [], o, ty, x, h => by
    rw [wildParts, List.mem_singleton] at h
    subst h
    exact .nil _ _
  | .field f :: rest, o, ty, x, h => by
    rw [wildParts] at h
    cases hf : σ.field ty f with
    | none =>
      rw [hf] at h
      cases h
    | some r =>
      obtain ⟨i, el⟩ := r
      rw [hf] at h
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
      show TypeLeads σ (tagsOf o) ty ([i] ++ y.1) y.2
      refine .cons [i] y.1 el y.2 (.field f i el hf) ?_
      rw [tagsOf_below]
      exact wild_leads rest _ el y hy
  | .payload vn f :: rest, o, ty, x, h => by
    obtain ⟨vs, i, el, hv, hf, hc, y, hy, rfl⟩ := payload_mem h
    obtain ⟨some_, same⟩ := Bool.and_eq_true_iff.1 hc
    show TypeLeads σ (tagsOf o) ty ([i] ++ y.1) y.2
    refine .cons [i] y.1 el y.2 (.payload vn f vs i el hv hf ?_ ?_) ?_
    · rw [tagsOf_nil]
      exact some_
    · rw [tagsOf_nil]
      exact beq_iff_eq.1 same
    · rw [tagsOf_below]
      exact wild_leads rest _ el y hy
  | .index s :: rest, o, ty, x, h => by
    rw [wildParts] at h
    cases he : σ.element ty with
    | none =>
      rw [he] at h
      cases h
    | some el =>
      rw [he] at h
      cases hs : o.bind (·.at? (slotsBelow σ false ty)) with
      | none =>
        rw [hs] at h
        cases h
      | some slots =>
        rw [hs] at h
        obtain ⟨k, _, hk⟩ := List.mem_flatMap.1 h
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hk
        have path : slotsBelow σ false ty ++ k :: y.1 = σ.toRelSetting.slotPath ty k ++ y.1 := by
          show σ.slotsPath ty ++ k :: y.1 = (σ.slotsPath ty ++ [k]) ++ y.1
          rw [List.append_assoc]
          rfl
        show TypeLeads σ (tagsOf o) ty (slotsBelow σ false ty ++ k :: y.1) y.2
        rw [path]
        refine .cons _ y.1 el y.2 (.slot k el he) ?_
        have part : (o.bind fun w => w.at? (σ.toRelSetting.slotPath ty k)) = slots.at? [k] := by
          show (o.bind fun w => w.at? (σ.slotsPath ty ++ [k])) = _
          rw [bind_at_append]
          have hs : (o.bind fun w => w.at? (σ.slotsPath ty)) = some slots := hs
          rw [hs]
          rfl
        rw [tagsOf_below, part]
        exact wild_leads rest _ el y hy

private theorem tail_leads : ∀ (n : Nat) (o : Owned) (ty : σ.Ty) (y : Path × Owned × σ.Ty),
    y ∈ tailValues σ n false o ty → TypeLeads σ (tagsIn o) ty y.1 y.2.2
  | 0, o, ty, y, h => by
    rw [tailValues, List.mem_singleton] at h
    subst h
    exact .nil _ _
  | n + 1, o, ty, y, h => by
    rw [tailValues] at h
    rcases List.mem_cons.1 h with h | h
    · subst h
      exact .nil _ _
    · obtain ⟨s, _, h⟩ := List.mem_flatMap.1 h
      obtain ⟨x, hx, w, hw, z, hz, rfl⟩ := mem_underParts.1 h
      refine leads_append (wild_leads [s] (some o) ty x hx) ?_
      show TypeLeads σ (fun r => tagsIn o (x.1 ++ r)) x.2 z.1 z.2.2
      rw [tagsIn_below hw]
      exact tail_leads n w x.2 z hz

private theorem below_leads {o : Owned} {ty : σ.Ty} {R : SPath} {y : Path × Owned × σ.Ty}
    (h : y ∈ valuesBelow σ false o ty R) : TypeLeads σ (tagsIn o) ty y.1 y.2.2 := by
  unfold valuesBelow at h
  obtain ⟨x, hx, w, hw, z, hz, rfl⟩ := mem_underParts.1 h
  refine leads_append (wild_leads R (some o) ty x hx) ?_
  show TypeLeads σ (fun r => tagsIn o (x.1 ++ r)) x.2 z.1 z.2.2
  rw [tagsIn_below hw]
  exact tail_leads _ w x.2 z hz

/-- A place a location names is one the version's own types lead to. An
unknown tail is no obstacle: it stands for a value the content has. -/
theorem names_leads (laws : StateLaws σ) {l : HeaderLoc} {w : Owned} {ty el : σ.Ty} {q : Path}
    (h : l.names σ false w ty el q = true) : TypeLeads σ (tagsIn w) ty q el := by
  unfold HeaderLoc.names at h
  dsimp only at h
  cases hc : l.cover with
  | false =>
    rw [hc, ite_eq_right Bool.false_ne_true] at h
    obtain ⟨x, hx, e⟩ := List.any_eq_true.1 h
    obtain ⟨e1, e2⟩ := Bool.and_eq_true_iff.1 e
    have way := wild_leads _ (some w) ty x hx
    rw [beq_iff_eq.1 e1, laws.same_ty _ _ e2] at way
    exact way
  | true =>
    rw [hc, ite_eq_left (rfl : true = true)] at h
    obtain ⟨x, hx, e⟩ := List.any_eq_true.1 h
    obtain ⟨y, hy, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    obtain ⟨e1, e2⟩ := Bool.and_eq_true_iff.1 e
    have e1 : y.1 ++ z.1 = q := beq_iff_eq.1 e1
    have e2 : z.2 = el := laws.same_ty _ _ e2
    rw [← e1, ← e2]
    refine leads_append (below_leads hy) ?_
    rw [tagsIn_below (valuesBelow_tags hy).1]
    exact wild_leads _ (some y.2.1) y.2.2 z hz

/-- What a captured place refers to: the reference's own type, or that of an
element where the capture is a run. -/
private def partTy (refTy : Option σ.Ty) : Held → Option σ.Ty
  | .range .. => (refTy.bind σ.referent).bind σ.element
  | _ => refTy.bind σ.referent

private theorem captured_leads (laws : StateLaws σ) {src : RangeSource} {locs : List HeaderLoc}
    (plain : src.projection = none) (some_ : locs ≠ []) {base : Option Place} {parent cap : Option Held}
    {refTy : Option σ.Ty} {ty : σ.Ty} {w : Owned}
    (inside : RangeSource.within { src with locs } σ base parent cap refTy (some ty) (some w) = true) :
    ∃ h, cap = some h ∧ ∀ p ∈ heldPlaces h, ∃ q el, src.versionPath base parent p = some q ∧
      partTy refTy h = some el ∧ TypeLeads σ (tagsIn w) ty q el := by
  unfold RangeSource.within at inside
  rcases Bool.or_eq_true_iff.1 inside with h | h
  · exact absurd (List.isEmpty_iff.1 h) some_
  cases cap with
  | none => cases h
  | some c =>
    refine ⟨c, rfl, fun p hp => ?_⟩
    rw [Option.any_some] at h
    dsimp only at h
    have found := (Bool.and_eq_true_iff.1 (List.all_eq_true.1 h p hp)).1
    obtain ⟨l, _, named⟩ := List.any_eq_true.1 found
    have named := (Bool.and_eq_true_iff.1 named).2
    unfold RangeSource.placed at named
    split at named
    · next q ty' w' el hq hty hw hel =>
      cases hty
      cases hw
      have flag : ({ src with locs } : RangeSource).projection.isSome = false := by
        show src.projection.isSome = false
        rw [plain]
        rfl
      rw [flag] at named
      refine ⟨q, el, hq, ?_, names_leads laws named⟩
      cases c <;> exact hel
    · cases named

private theorem suffix_leads {idx : String → Option Int} {w child : Owned} {ty el t target : σ.Ty} {q tail : Path}
    {path : SPath} (way : TypeLeads σ (tagsIn w) ty q el) (at_ : w.at? q = some child)
    (walk : walkPath σ idx child el path = some (tail, t)) (leads : pathTy σ el path = some target) :
    TypeLeads σ (tagsIn w) ty (q ++ tail) target := by
  have same := Option.some.inj ((walk_type walk).symm.trans leads)
  subst same
  refine leads_append way ?_
  rw [tagsIn_below at_]
  exact leads_of_walk _ _ _ _ _ walk

/-- The version's path of an address below a captured reference has the type
the reference and the path give. -/
theorem address_leads (laws : StateLaws σ) {src : RangeSource} {locs : List HeaderLoc}
    (plain : src.projection = none) (some_ : locs ≠ []) {idx : String → Option Int} {base : Option Place}
    {parent cap : Option Held} {refTy : Option σ.Ty} {ty target : σ.Ty} {w : Owned} {path : SPath} {p : Place}
    {q : Path}
    (inside : RangeSource.within { src with locs } σ base parent cap refTy (some ty) (some w) = true)
    (at_ : src.address σ idx base parent cap refTy (some w) path = some (p, q))
    (leads : ((refTy.bind σ.referent).bind fun t => pathTy σ t path) = some target) :
    TypeLeads σ (tagsIn w) ty q target := by
  obtain ⟨h, rfl, led⟩ := captured_leads laws plain some_ inside
  cases h with
  | owned x =>
    have at_ : src.elementAddress σ idx base parent (some (.owned x)) refTy (some w) path = some (p, q) := at_
    unfold RangeSource.elementAddress at at_
    split at at_
    · obtain ⟨z, _, at_⟩ := Option.bind_eq_some_iff.1 at_
      obtain ⟨_, _, at_⟩ := Option.bind_eq_some_iff.1 at_
      obtain ⟨h', eq, at_⟩ := Option.bind_eq_some_iff.1 at_
      cases eq
      cases at_
    · cases at_
  | ref p1 ks =>
    have at_ : src.placeAddress σ idx base parent p1 refTy (some w) path = some (p, q) := at_
    unfold RangeSource.placeAddress at at_
    obtain ⟨q1, hq, at_⟩ := Option.bind_eq_some_iff.1 at_
    obtain ⟨el, hel, at_⟩ := Option.bind_eq_some_iff.1 at_
    obtain ⟨w', hw, at_⟩ := Option.bind_eq_some_iff.1 at_
    cases hw
    obtain ⟨q0, el', hq', hel', way⟩ := led p1 (List.mem_singleton.2 rfl)
    obtain rfl := Option.some.inj (hq'.symm.trans hq)
    have hel' : refTy.bind σ.referent = some el' := hel'
    obtain rfl := Option.some.inj (hel'.symm.trans hel)
    rw [hel, Option.bind_some] at leads
    split at at_
    · next empty =>
      obtain ⟨_, _, at_⟩ := Option.bind_eq_some_iff.1 at_
      cases at_
      rw [List.isEmpty_iff.1 empty] at leads
      obtain rfl := Option.some.inj leads
      exact way
    · obtain ⟨child, hc, at_⟩ := Option.bind_eq_some_iff.1 at_
      obtain ⟨⟨tail, t⟩, walk, at_⟩ := Option.bind_eq_some_iff.1 at_
      cases at_
      exact suffix_leads way hc walk leads
  | range b es ks =>
    have at_ : src.elementAddress σ idx base parent (some (.range b es ks)) refTy (some w) path = some (p, q) := at_
    unfold RangeSource.elementAddress at at_
    split at at_
    · next x rest _ =>
      obtain ⟨z, _, at_⟩ := Option.bind_eq_some_iff.1 at_
      obtain ⟨_, _, at_⟩ := Option.bind_eq_some_iff.1 at_
      obtain ⟨h', eq, at_⟩ := Option.bind_eq_some_iff.1 at_
      cases eq
      split at at_
      · next p1 hd =>
        have hd : (es[z.toNat]?).map Sum.inl = some (.inl p1 : Place ⊕ Nat) := hd
        obtain ⟨e, slot, eq⟩ := Option.map_eq_some_iff.1 hd
        cases eq
        obtain ⟨q1, hq, at_⟩ := Option.bind_eq_some_iff.1 at_
        obtain ⟨el, hel, at_⟩ := Option.bind_eq_some_iff.1 at_
        obtain ⟨w', hw, at_⟩ := Option.bind_eq_some_iff.1 at_
        cases hw
        obtain ⟨q0, el', hq', hel', way⟩ := led p1 (List.mem_of_getElem? slot)
        obtain rfl := Option.some.inj (hq'.symm.trans hq)
        have hel' : (refTy.bind σ.referent).bind σ.element = some el' := hel'
        obtain rfl := Option.some.inj (hel'.symm.trans hel)
        obtain ⟨run, hrun, elem⟩ := Option.bind_eq_some_iff.1 hel
        rw [hrun, Option.bind_some] at leads
        have leads : ((σ.element run).bind fun t => pathTy σ t rest) = some target := leads
        rw [elem, Option.bind_some] at leads
        split at at_
        · next empty =>
          obtain ⟨_, _, at_⟩ := Option.bind_eq_some_iff.1 at_
          cases at_
          rw [List.isEmpty_iff.1 empty] at leads
          obtain rfl := Option.some.inj leads
          exact way
        · obtain ⟨child, hc, at_⟩ := Option.bind_eq_some_iff.1 at_
          obtain ⟨⟨tail, t⟩, walk, at_⟩ := Option.bind_eq_some_iff.1 at_
          cases at_
          exact suffix_leads way hc walk leads
      · cases at_
    · cases at_

/-- Whether the reference a target is written through has a location, where
the target is no plain place. The write then asks that a location names what
the reference holds. -/
def Located (st : State σ) (ref : String) (t : RefTarget) : Prop :=
  t.capture ≠ .plain → (st.writeSource (st.locationsOf t) t.root (t.capture.source (st.canon ref))).locs ≠ []

/-- A write through a reference goes to a typed path of the version of an
ordinary parameter's referent, whichever way the reference was taken. The
type is that of the path below the reference. -/
theorem through_leads (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) {v : SValuation} {s : Store}
    {ref ver : String} {t : RefTarget} {path : SPath} {g : Held} {rty ty target : σ.Ty} {w : Owned} {p z : Place}
    {q : Path} (goes : throughPlace σ st v s ref t path = some p) (resolves : targetAt σ st v s t g rty = true)
    (refers : (st.tyOf (st.canon ref)).bind σ.referent = some rty) (plain : st.projectionOf t.root = none)
    (place : v.place t.root = some z) (root : st.rootVer t.root = some ver) (type : st.tyOf ver = some ty)
    (content : contentValue (evalAll σ v st) ver = some w) (located : Located st ref t) (at_ : p = z.below q)
    (leads : pathTy σ rty path = some target) : TypeLeads σ (tagsIn w) ty q target := by
  rcases throughPlace_at goes with ⟨one, direct⟩ | ⟨other, inside, q', addr⟩
  · have one : t.capture = .plain := beq_iff_eq.1 one
    obtain ⟨q', t', walk, location⟩ := place_walk plain direct place root type content
    have same : q' = q := List.append_cancel_left (congrArg Place.path (location.symm.trans at_))
    subst same
    have ends : pathTy σ ty (t.path ++ path.canonical st.canon) = some target := by
      rw [DescribeProof.RootTypes.pathTy_append, target_type laws one resolves root type, Option.bind_some,
        ValueActs.pathTy_canonical]
      exact leads
    obtain rfl := Option.some.inj ((walk_type walk).symm.trans ends)
    exact leads_of_walk _ _ _ _ _ walk
  · have other : t.capture ≠ .plain := by
      intro eq
      rw [eq] at other
      simp at other
    have lands := rangeAddress_lands place addr
    unfold Lands at lands
    rw [plain] at lands
    have same : q' = q := List.append_cancel_left (congrArg Place.path (lands.symm.trans at_))
    subst same
    have spec := (rangeAddress_spec addr).1
    have version : ((st.rootVer t.root).bind (contentValue (evalAll σ v st))) = some w := by
      rw [root]
      exact content
    change (st.rangeSource t.root (t.capture.source (st.canon ref))).address σ _ _ _ _ _
      ((st.rootVer t.root).bind (contentValue (evalAll σ v st))) _ = _ at spec
    rw [version] at spec
    have named := heldWithin_at inside root
    rw [type, content] at named
    have well := Extend.wellFormed_iff.mp wf
    have source : ∃ sty, (st.tyOf (st.canon (t.capture.source (st.canon ref)))).bind σ.referent = some sty ∧
        pathTy σ sty t.capture.below = some rty := by
      have self : st.canon (st.canon ref) = st.canon ref := by
        obtain ⟨u, known, _⟩ := Option.bind_eq_some_iff.1 refers
        exact well.canon (has_of_tyOf known)
      have direct : ∃ sty, (st.tyOf (st.canon (st.canon ref))).bind σ.referent = some sty ∧
          pathTy σ sty [] = some rty := ⟨rty, by rw [self]; exact refers, rfl⟩
      cases capture : t.capture with
      | element par below =>
        obtain ⟨_, _, _, _, _, _, _, from_⟩ := sourceAt_of_targetAt (v' := v) (memo := evalAll σ v st)
          (tyOf := st.tyOf) resolves (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl
        cases g with
        | owned _ => exact from_.elim
        | range _ _ _ =>
          have run := from_.1
          rw [capture] at run
          cases run
        | ref _ _ =>
          rcases from_ with ⟨eq, _⟩ | ⟨saved, _⟩ | ⟨par', below', _, sty, eq, _, sourceTy, ⟨rty', led, same⟩, _⟩
          · rw [capture] at eq
            cases eq
          · rw [capture] at saved
            cases saved
          · rw [capture] at eq
            cases eq
            obtain ⟨u, known, _⟩ := Option.bind_eq_some_iff.1 sourceTy
            refine ⟨sty, ?_, ?_⟩
            · show (st.tyOf (st.canon par)).bind σ.referent = some sty
              rw [well.canon (has_of_tyOf known)]
              exact sourceTy
            · rw [laws.same_ty _ _ same]
              exact led
      | plain => exact absurd capture other
      | formal _ => exact direct
      | interval _ _ _ _ => exact direct
      | page _ => exact direct
      | segment _ => exact direct
      | all => exact direct
      | saved _ => exact direct
    obtain ⟨sty, sourceTy, below⟩ := source
    refine address_leads laws (src := st.rangeSource t.root (t.capture.source (st.canon ref)))
      (locs := (st.writeSource (st.locationsOf t) t.root (t.capture.source (st.canon ref))).locs)
      plain (located other) named spec ?_
    show ((st.tyOf (st.canon (t.capture.source (st.canon ref)))).bind σ.referent).bind _ = _
    rw [sourceTy, Option.bind_some, DescribeProof.RootTypes.pathTy_append, below, Option.bind_some,
      ValueActs.pathTy_canonical]
    exact leads

end Kernel.StateProof
