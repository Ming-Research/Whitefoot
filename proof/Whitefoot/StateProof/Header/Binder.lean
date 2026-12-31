module

public import Whitefoot.StateProof.Extend.Header
public import Whitefoot.StateProof.Header.Kept
public import Whitefoot.StateProof.PointReads

/-!
# A loop's counted binder at its header: `HeaderBinderCovered` (#1745)

The binder's value at the header and the reads of its endpoints extend a
valuation that covers an arrival with the header's versions and summaries to
one that covers it with the binder [STATE-5].

- `Counts` says what the arrival's store holds: at the endpoints' places two
  integers, at the binder's place one no less than the lower and, where
  entering the loop derives that the endpoints are ordered, at most the
  upper. `headerCounts` proves it of every arrival by induction. The next
  binder's content has the endpoints' type because the next-header input's
  state covers the arrival and holds a version of that type at the root of
  the binder's next value; the bounds do not give it.
- `ReadInv` says what the reads of the endpoints keep. They request no read
  of a referent, so each adds at most one value, the whole of its root's
  version, and the valuation that covered the arrival before them covers it
  after them (`valuesFor_reads`).
- `headerValues_counted` says what the header's state with the binder is over
  the state its endpoints are read in, at the endpoints' type.
- `binder_covers` adds the binder's value, its version, its name and the two
  facts, over the valuation with the binder's content supplied.
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace HeaderBinder

open Growing ValueActs Extend
open HeaderSummary (headerArrival_source version_of_type)
open Iterations (SharesRoots formal?_known fromFirst headerParts_of patterns sharesRoots_of unwritten_held)
open ReadKey (readKey_free whole_version)

variable {σ : StateSetting}

/-! ## The read of a whole version -/

/-- What the read of a whole version gives: a state that covers the arrival
under the same valuation, with a value of the version's type and content. -/
structure WholeRead (st T : State σ) (a : ArrivalAt σ) (v : SValuation) (name : String) (ty : σ.Ty) (hd : Held) :
    Prop where
  kept : Kept st T
  sub : ∀ n ∈ st.nodes, n ∈ T.nodes
  covers : CoversUnder σ T a v
  value : ∃ sv, (⟨T.canon name, .val sv, ty⟩ : SNode σ) ∈ T.nodes
  content : contentIn (evalAll σ v T) (T.canon name) = some hd

theorem readVer_whole (hl : StateLaws σ) {st : State σ} (w : WF st) {a : ArrivalAt σ} {v : SValuation}
    {ver : String} {ty : σ.Ty} {hd : Held} (hver : st.isVer ver = true) (hty : st.tyOf ver = some ty)
    (hcon : contentIn (evalAll σ v st) ver = some hd) (hin : inTypeRange σ hd ty = true)
    (hc : CoversUnder σ st a v) :
    WholeRead st (st.readVer (st.readKey ver []) ver []) a v (st.readKey ver []) ty hd := by
  have hw := w.wellFormed
  have hwT := (readVer_wf hl w (readKey_name hl w ver []) hver (fun i hi => by cases hi)).wf.wellFormed
  have G := grow_readVer (readKey_free st ver []) ver []
  have hhas := has_of_isVer hver
  obtain ⟨n, hn, hname, hnt, ⟨sv, hk⟩, _, hcn, hf⟩ := whole_version hl hwT (v := v) hver (Grow.refl _)
    ((tyOf_cases hw hwT G.mem (Or.inl hhas)).trans hty)
    ((content_cases v hw hwT G.mem (Or.inl hhas)).trans hcon) hin
  refine ⟨G.kept, G.mem, kept_covers hw hwT G.mem G.kept (fun f hm => ?_) hc, ⟨sv, ?_⟩, by rw [← hname]; exact hcn⟩
  · rcases hf f hm with h | ⟨m, hm', ⟨_, hk'⟩, hsome, hs⟩
    · exact Or.inl h
    · exact Or.inr (typeFact_true hl hwT a hm' hk' hsome hs)
  · obtain ⟨nm, kind, nty⟩ := n
    cases hk
    have h2 : nm = _ := hname
    have h3 : nty = ty := hnt
    rw [← h2, ← h3]
    exact hn

/-! ## The reads of the endpoints -/

/-- What reads of names with no request keep, over a state that covers an
arrival: the state covers it under the same valuation, and each name read
has a value of the type and content of its root's version. -/
structure ReadInv (st0 : State σ) (a : ArrivalAt σ) (v : SValuation) (r : State σ × ReadMap) : Prop where
  wf : WF r.1
  sub : ∀ n ∈ st0.nodes, n ∈ r.1.nodes
  kept : Kept st0 r.1
  covers : CoversUnder σ r.1 a v
  noRequest : NoRequest r.2
  value : ∀ x y, r.2.name x = some y → ∃ rt ver ty sv hd, st0.names.lookup x = some rt ∧
    st0.rootVer rt = some ver ∧ st0.tyOf ver = some ty ∧ contentIn (evalAll σ v st0) ver = some hd ∧
    (⟨y, .val sv, ty⟩ : SNode σ) ∈ r.1.nodes ∧ contentIn (evalAll σ v r.1) y = some hd

theorem ReadInv.idle {st0 st : State σ} {a : ArrivalAt σ} {v : SValuation} {m : ReadMap}
    (h : ReadInv st0 a v (st, m)) {r : State σ × ReadMap} (i : Idle st r) (hn : r.2.name = m.name) :
    ReadInv st0 a v r := by
  obtain ⟨s, n⟩ := r
  have hs : s = st := i.state
  subst hs
  exact ⟨h.wf, h.sub, h.kept, h.covers, i.noRequest, fun x y hy => h.value x y (by rw [← hn]; exact hy)⟩

theorem nameStep_reads (hl : StateLaws σ) {st0 : State σ} (w0 : WF st0) {a : ArrivalAt σ} {v : SValuation}
    {acc : State σ × ReadMap} (h : ReadInv st0 a v acc) (x : String)
    (hx0 : ∀ rt ver, st0.names.lookup x = some rt → st0.rootVer rt = some ver → ∃ ty hd,
      st0.tyOf ver = some ty ∧ contentIn (evalAll σ v st0) ver = some hd ∧ inTypeRange σ hd ty = true) :
    ReadInv st0 a v (nameStep (fun _ => none) acc x) := by
  obtain ⟨st, m⟩ := acc
  have w : WF st := h.wf
  have hsub0 : ∀ n ∈ st0.nodes, n ∈ st.nodes := h.sub
  have hkept : Kept st0 st := h.kept
  unfold nameStep
  dsimp only
  cases hx : st.names.lookup x with
  | none => exact h
  | some r =>
    dsimp only
    cases hr : st.rootVer r with
    | none => exact h
    | some ver =>
      dsimp only
      split
      · exact h
      next hv =>
      have hver : st.isVer ver = true := by
        cases hc : st.isVer ver with
        | true => rfl
        | false => exact absurd (by rw [hc]; rfl) hv
      have hx' : st0.names.lookup x = some r := by
        rw [← hkept.names]
        exact hx
      have hr' : st0.rootVer r = some ver := by
        unfold State.rootVer at hr ⊢
        rw [← hkept.roots]
        exact hr
      obtain ⟨ty, hd, hty0, hcon0, hin⟩ := hx0 r ver hx' hr'
      have hhas0 : st0.has ver = true := has_of_tyOf hty0
      have hty : st.tyOf ver = some ty := by
        rw [tyOf_cases w0.wellFormed w.wellFormed hsub0 (Or.inl hhas0)]
        exact hty0
      have hcon : contentIn (evalAll σ v st) ver = some hd := by
        rw [content_cases v w0.wellFormed w.wellFormed hsub0 (Or.inl hhas0)]
        exact hcon0
      have hp : st.projectionOf r = none := by
        unfold State.projectionOf
        rw [formal?_of_name hx]
        rfl
      have he : st.readInto (st.readKey ver []) r [] = st.readVer (st.readKey ver []) ver [] := by
        simp only [State.readInto, hr, hp]
      have R := readVer_whole hl w hver hty hcon hin h.covers
      have hwT := (readVer_wf hl w (readKey_name hl w ver []) hver (fun i hi => by cases hi)).wf
      rw [he]
      generalize st.readVer (st.readKey ver []) ver [] = st1 at R hwT ⊢
      obtain ⟨hk1, hs1, hc1, ⟨sv, hn1⟩, hcon1⟩ := R
      generalize st1.canon (st.readKey ver []) = ref at hn1 hcon1 ⊢
      have h1 : ReadInv st0 a v (st1, { m with name := fun y => if y == x then some ref else m.name y }) := by
        refine ⟨hwT, fun n hn => hs1 n (hsub0 n hn), hkept.trans hk1, hc1,
          ⟨h.noRequest.requests, h.noRequest.deref, h.noRequest.entryDeref⟩, fun y z hy => ?_⟩
        have hy' : (if (y == x) = true then some ref else m.name y) = some z := hy
        split at hy'
        · next hyx =>
          have hyx' : y = x := beq_iff_eq.1 hyx
          have hz : ref = z := Option.some.inj hy'
          subst hyx'
          subst hz
          exact ⟨r, ver, ty, sv, hd, hx', hr', hty0, hcon0, hn1, hcon1⟩
        · obtain ⟨rt, ver', ty', sv', hd', e1, e2, e3, e4, e5, e6⟩ := h.value y z hy'
          refine ⟨rt, ver', ty', sv', hd', e1, e2, e3, e4, hs1 _ e5, ?_⟩
          exact (content_sub v w.wellFormed hwT.wellFormed hs1 _ e5).trans e6
      cases hs : st1.singleTarget ref with
      | none => exact h1.idle (mapAlternatives_idle h1.noRequest x ref _) (mapAlternatives_name _ _ x ref _)
      | some t =>
        dsimp only
        cases ht : st1.rootVer t.root with
        | none => exact h1
        | some tv => exact h1.idle (mapSelections_idle h1.noRequest x ref t _ true) (mapSelections_name _ _ x ref t _ _ true)

/-- Names read with no request, each of whose roots' versions has a content
in its type's range. -/
theorem valuesFor_reads (hl : StateLaws σ) {st : State σ} (w : WF st) {a : ArrivalAt σ} {v : SValuation}
    (hc : CoversUnder σ st a v) (xs : List String)
    (hxs : ∀ x ∈ xs, ∀ rt ver, st.names.lookup x = some rt → st.rootVer rt = some ver → ∃ ty hd,
      st.tyOf ver = some ty ∧ contentIn (evalAll σ v st) ver = some hd ∧ inTypeRange σ hd ty = true) :
    ReadInv st a v (st.valuesFor xs (fun _ => none) (some [])) := by
  rw [valuesFor_eq]
  refine foldl_inv (ReadInv st a v) _
    (fun r x hx hr => nameStep_reads hl w hr x (hxs x (List.mem_eraseDups.1 hx))) _ ?_
  exact ⟨w, fun _ h => h, Kept.refl st, hc, ⟨rfl, fun _ => rfl, fun _ => rfl⟩, fun _ _ h => by cases h⟩

/-- The steps of a list of names map each of them whose root has a version,
and keep what the map gave before. -/
theorem names_mapped (hl : StateLaws σ) {st0 : State σ} (ev : String → Option String) :
    ∀ (l : List String) (t : State σ) (m : ReadMap), MapInv st0 (t, m) ∧ NamesInv (t, m) → ∀ x,
      (x ∈ l ∧ ∃ r ver, t.names.lookup x = some r ∧ t.rootVer r = some ver) ∨ (m.name x).isSome = true →
        ((l.foldl (nameStep ev) (t, m)).2.name x).isSome = true
  | [], _, _, _, _, h => by
    rcases h with ⟨h, _⟩ | h
    · cases h
    · exact h
  | y :: l, t, m, hinv, x, h => by
    have hw : t.WellFormed = true := WF.wellFormed hinv.1.wf
    have g := PointReads.name_grow ev hw m y
    have hi := nameStep_inv hl ev hinv y
    have hself : ∀ r ver, t.names.lookup y = some r → t.rootVer r = some ver →
        ((nameStep ev (t, m) y).2.name y).isSome = true := by
      intro r ver hx hr
      rw [PointReads.nameStep_resolved hx hr (wf_rootVer hw _ (mem_of_lookup _ hr)),
        (PointReads.tail_grow ev _ _ y _).2.1.name]
      show (if (y == y) = true then some (PointReads.headName t r ver) else m.name y).isSome = true
      rw [beq_self_eq_true]
      rfl
    have hidle : (¬ ∃ r ver, t.names.lookup y = some r ∧ t.rootVer r = some ver) →
        nameStep ev (t, m) y = (t, m) := fun hno =>
      PointReads.nameStep_unresolved fun r ver hx hr => hno ⟨r, ver, hx, hr⟩
    rw [List.foldl_cons]
    generalize nameStep ev (t, m) y = r0 at g hi hself hidle ⊢
    obtain ⟨t', m'⟩ := r0
    refine names_mapped hl ev l t' m' hi x ?_
    by_cases hxy : x = y
    · subst hxy
      right
      by_cases hres : ∃ r ver, t.names.lookup x = some r ∧ t.rootVer r = some ver
      · obtain ⟨r, ver, h1, h2⟩ := hres
        exact hself r ver h1 h2
      · rcases h with ⟨_, h⟩ | h
        · exact absurd h hres
        · have he : m' = m := congrArg Prod.snd (hidle hres)
          rw [he]
          exact h
    · rcases h with ⟨hm, r, ver, h1, h2⟩ | h
      · left
        refine ⟨(List.mem_cons.1 hm).resolve_left hxy, r, ver, ?_, ?_⟩
        · rw [g.grow.kept.names]
          exact h1
        · unfold State.rootVer at h2 ⊢
          rw [g.grow.kept.roots]
          exact h2
      · right
        have he : m'.name x = m.name x := g.name x hxy
        rw [he]
        exact h

/-- Each name read whose root has a version has a value. -/
theorem valuesFor_named (hl : StateLaws σ) {st : State σ} (w : WF st) {xs : List String}
    {ev : String → Option String} {us : Option (List ReadUse)} {x r ver : String} (hx : x ∈ xs)
    (hr : st.names.lookup x = some r) (hv : st.rootVer r = some ver) :
    ((st.valuesFor xs ev us).2.name x).isSome = true := by
  rw [valuesFor_eq]
  exact names_mapped hl ev xs.eraseDups st _ ⟨MapInv.start w rfl, fun _ _ h => by cases h⟩ x
    (Or.inl ⟨List.mem_eraseDups.2 hx, r, ver, hr, hv⟩)

/-! ## What the store holds of an endpoint -/

/-- A root that is no formal's holds at its place the content of its
version, a value of the version's type. -/
theorem plain_agrees {st : State σ} {a : ArrivalAt σ} {v : SValuation} {r ver : String}
    (hc : CoversUnder σ st a v) (hf : st.formal? r = none) (hv : st.rootVer r = some ver) :
    ∃ p, a.place r = some p ∧ a.store.get? p = contentIn (evalAll σ v st) ver ∧
      ∀ h ty, a.store.get? p = some h → st.tyOf ver = some ty → typedHeld σ h ty = true := by
  obtain ⟨p, hp, hag⟩ := hc.2.2.2.1 (r, ver) (mem_of_lookup _ hv)
  unfold RootAgreement at hag
  dsimp only at hag hp
  rw [hf] at hag
  exact ⟨p, hp, hag.1, hag.2.1⟩

theorem int_of_range {h : Held} {ty : σ.Ty} (hr : (σ.range ty).isSome = true) (ht : typedHeld σ h ty = true) :
    ∃ b s z, h = .owned (.int b s z) := by
  have ht := inTypeRange_of_typedHeld ht
  unfold inTypeRange at ht
  obtain ⟨⟨lo, hi⟩, hr⟩ := Option.isSome_iff_exists.1 hr
  rw [hr] at ht
  cases h with
  | owned w =>
    cases w with
    | int b s z => exact ⟨b, s, z, rfl⟩
    | _ => simp at ht
  | _ => simp at ht

theorem heldAt_content {st : State σ} {a : ArrivalAt σ} {xs : List String} {x r ver : String} {p : Place}
    (h : HeldAt σ st a xs) (hx : x ∈ xs) (hl : st.names.lookup x = some r) (hv : st.rootVer r = some ver)
    (hp : a.place r = some p) : ∃ hd, a.store.get? p = some hd := by
  unfold HeldAt heldAt at h
  have h1 := List.all_eq_true.1 h x hx
  cases hg : a.store.get? p with
  | some hd => exact ⟨hd, rfl⟩
  | none => simp [hl, hv, hp, hg] at h1

theorem name_mem_valueReads {st : State σ} {xs : List String} {x r ver : String} (hx : x ∈ xs)
    (hl : st.names.lookup x = some r) (hv : st.rootVer r = some ver) : Term.name x ∈ st.valueReads xs := by
  apply valueReads_of_mem hx
  simp [State.valueReads, hl, hv]

/-- A name in scope reads in the point frame what its root's version holds. -/
theorem evalVal_point {st : State σ} {a : ArrivalAt σ} {v : SValuation} {x r ver : String} {p : Place} {w : Owned}
    {ty : σ.Ty} (hc : CoversUnder σ st a v) (hl : st.names.lookup x = some r) (hv : st.rootVer r = some ver)
    (hp : a.place r = some p) (hcon : contentIn (evalAll σ v st) ver = some (.owned w))
    (hty : st.tyOf ver = some ty) :
    evalVal σ.toRelSetting (pointFrame σ st v a) (.name x) = some (Val.ofOwned w) := by
  have hvp : v.place r = some p := by
    rw [hc.2.1]
    exact hp
  have hpe : pointEntry σ st v x = some { name := x, root := p.root, held := .owned w, ty } := by
    simp [pointEntry, hl, hv, hvp, hcon, hty]
  have hRl := pointFrame_lookup_of (a := a) hl hpe
  have hb : List.lookup x (pointFrame σ st v a).bound = none := rfl
  simp [evalVal, hb, hRl]

/-- The obligation that a counted loop's endpoints are ordered. -/
abbrev orderedEnds (b : Counted) : Obligation :=
  .holds .headerInvariant 0 (.rel (.cmp .le (.name b.lower) (.name b.upper))) none

theorem orderedEnds_reads (b : Counted) : (orderedEnds b).rootReads = [.name b.lower, .name b.upper] := by
  show rootReadsOf [] ((Term.name b.lower).reads ++ (Term.name b.upper).reads) = _
  rw [reads_name, reads_name]
  simp [rootReadsOf, Term.rootName?]

theorem orderedEnds_uses (b : Counted) : (orderedEnds b).readUses =
    [⟨[], b.lower, .name b.lower, none⟩, ⟨[], b.upper, .name b.upper, none⟩] := by
  have h : ∀ x, (Term.name x).readUses [] = [⟨[], x, .name x, none⟩] := fun x => by
    have hn : (Term.name x).norm = .name x := rfl
    simp [Term.readUses, hn, Term.usesIn]
  show (Term.name b.lower).readUses [] ++ (Term.name b.upper).readUses [] = _
  rw [h, h]
  rfl

/-- A root a name's value is read from holds an owned value. -/
theorem owned_of_value {f : RelFrame σ.toRelSetting} {x : String} {e : RootEntry σ.toRelSetting} {u : Val}
    (hb : List.lookup x f.bound = none) (he : f.lookup x = some e)
    (hv : evalVal σ.toRelSetting f (.name x) = some u) : ∃ w, e.held = .owned w := by
  simp only [evalVal, hb, he] at hv
  cases hh : e.held with
  | owned w => exact ⟨w, rfl⟩
  | ref p ks => rw [hh] at hv; cases hv
  | range b es ks => rw [hh] at hv; cases hv

/-- Endpoints a sound derivation orders in a state are ordered at an arrival
it covers. They are names read whole, whose sources are the reads held. -/
theorem ends_ordered {derives : State σ → Obligation → Bool} (hd : DerivesSound σ derives) {st : State σ}
    {a : ArrivalAt σ} {v : SValuation} {b : Counted} {zl zu : Int} (hc : CoversUnder σ st a v)
    (hfold : StoresFold a) (h : derives st (orderedEnds b) = true)
    (hr : frameReads σ (pointFrame σ st v a) [.name b.lower, .name b.upper] = true)
    (hlo : evalVal σ.toRelSetting (pointFrame σ st v a) (.name b.lower) = some (.int zl))
    (hhi : evalVal σ.toRelSetting (pointFrame σ st v a) (.name b.upper) = some (.int zu)) : zl ≤ zu := by
  have hall := List.all_eq_true.1 hr
  have h1 := hd st (orderedEnds b) (pointFrame σ st v a) v h (coversUnder_models hc)
    (by rw [orderedEnds_reads]; exact hr)
    ⟨(frameSources_of_covers hc (us := []) fun u hu => by cases hu).1, fun u hu => by
      rw [orderedEnds_uses] at hu
      rcases List.mem_cons.1 hu with rfl | hu
      · exact ⟨⟨hall _ List.mem_cons_self, fun e he _ => owned_of_value rfl he hlo⟩, fun _ he => by cases he⟩
      · rw [List.mem_singleton.1 hu]
        exact ⟨⟨hall _ (List.mem_cons_of_mem _ List.mem_cons_self), fun e he _ => owned_of_value rfl he hhi⟩,
          fun _ he => by cases he⟩⟩
    (constantsInStore_stores hfold rfl rfl)
  have h2 : evalRel σ.toRelSetting (pointFrame σ st v a) (.cmp .le (.name b.lower) (.name b.upper)) = some true := h1
  simpa [evalRel, hlo, hhi, Cmp.eval] using h2

/-! ## The endpoints of a formed header -/

/-- What `HeaderInfo.formedIn` gives of a counted binder: its endpoints'
roots `rl` and `ru` hold versions of one type `tl` that has a range, the root
of its next value holds that type in each next-header input, an entry
version its root has belongs to a root the entering state has, and a version
that root has there has that type. -/
structure CountedOk (entering : State σ) (nexts : List (State σ)) (h : HeaderInfo) (b : Counted)
    (rl ru vl vu : String) (tl : σ.Ty) : Prop where
  nameLower : entering.names.lookup b.lower = some rl
  nameUpper : entering.names.lookup b.upper = some ru
  verLower : entering.rootVer rl = some vl
  verUpper : entering.rootVer ru = some vu
  tyLower : entering.tyOf vl = some tl
  tyUpper : entering.tyOf vu = some tl
  range : (σ.range tl).isSome = true
  entry : entering.has (entryVerName b.root) = true → (entering.rootVer b.root).isSome = true
  next : ∀ s ∈ nexts, s.formal? b.next = none ∧ ∃ ver, s.rootVer b.next = some ver ∧ s.tyOf ver = some tl
  apart : entering.bindingsApart [b.lower, b.upper] = true
  root : ∀ ty, entering.versionType b.root [] = some ty → ty = tl

theorem countedOk_of (hl : StateLaws σ) {entering : State σ} {nexts : List (State σ)} {h : HeaderInfo}
    (hf : h.formedIn entering nexts = true) {b : Counted} (hc : h.counted = some b) :
    ∃ rl ru vl vu tl, CountedOk entering nexts h b rl ru vl vu tl := by
  have hend : h.endpoints = [b.lower, b.upper] := by
    unfold HeaderInfo.endpoints
    rw [hc]
    rfl
  unfold HeaderInfo.formedIn at hf
  simp only [Bool.and_eq_true, and_assoc] at hf
  obtain ⟨_, _, _, c4, _, _, _, _, _, c10⟩ := hf
  rw [hend] at c4
  simp only [hc, Bool.and_eq_true, and_assoc] at c10
  obtain ⟨e1, e2, _⟩ := c10
  cases hnl : entering.names.lookup b.lower with
  | none => simp [hnl] at e2
  | some rl =>
    cases hnu : entering.names.lookup b.upper with
    | none => simp [hnl, hnu] at e2
    | some ru =>
      cases htl : entering.versionType rl [] with
      | none => simp [hnl, hnu, htl] at e2
      | some tl =>
        cases htu : entering.versionType ru [] with
        | none => simp [hnl, hnu, htl, htu] at e2
        | some tu =>
          simp only [hnl, hnu, Option.bind_some, htl, htu, Bool.and_eq_true] at e2
          obtain ⟨⟨⟨r1, r2⟩, r5⟩, r3⟩ := e2
          have htt := hl.same_ty _ _ r2
          subst htt
          obtain ⟨vl, a1, a2⟩ := version_of_type htl
          obtain ⟨vu, a3, a4⟩ := version_of_type htu
          refine ⟨rl, ru, vl, vu, tl, ⟨hnl, hnu, a1, a3, a2, a4, r1, fun he => ?_, fun s hs => ?_, c4,
            fun ty hty => ?_⟩⟩
          · rw [Bool.or_eq_true] at e1
            rcases e1 with e | e
            · exact e
            · rw [he] at e
              cases e
          · have r4 := List.all_eq_true.1 r3 s hs
            rw [Bool.and_eq_true] at r4
            cases hv : s.versionType b.next [] with
            | none =>
              rw [hv] at r4
              cases r4.2
            | some t =>
              rw [hv] at r4
              have ht : σ.sameTy tl t = true := r4.2
              have htt := hl.same_ty _ _ ht
              subst htt
              exact ⟨Option.isNone_iff_eq_none.1 r4.1, version_of_type hv⟩
          · rw [hty] at r5
            have ht : σ.sameTy tl ty = true := r5
            exact (hl.same_ty _ _ ht).symm

/-! ## The binder and its endpoints at every arrival -/

theorem targetAt_owned (s : State σ) (v : SValuation) (store : Store) (t : RefTarget) (w : Owned) (ty : σ.Ty) :
    targetAt σ s v store t (.owned w) ty = false := by
  unfold targetAt
  dsimp only [Id.run, pure, bind]
  repeat' split
  all_goals rfl

/-- A root that holds an owned value is none a loop summarizes: a summary
agrees with a reference. -/
theorem not_summarized {st : State σ} {h : HeaderInfo} {v : SValuation} {a : ArrivalAt σ} {r : String} {p : Place}
    {w : Owned} (hs : summaryAgreement σ st h v a = true) (hp : a.place r = some p)
    (ho : a.store.get? p = some (.owned w)) : h.summaries.any (·.1 == r) = false := by
  cases hh : h.summaries.any (·.1 == r) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨⟨r', ts⟩, hm, he⟩ := List.any_eq_true.1 hh
    have he' : r' = r := beq_iff_eq.1 he
    subst he'
    unfold summaryAgreement at hs
    have h1 := List.all_eq_true.1 hs (r', ts) hm
    clear hs hh
    dsimp only [Id.run, pure, bind] at h1
    simp only [hp, ho, targetAt_owned] at h1
    repeat' split at h1
    all_goals first
      | (cases h1; done)
      | (simp only [Bool.and_false, Bool.false_eq_true] at h1; done)
      | (simp only [Bool.not_false, not_true_eq_false] at *; done)

/-- What an arrival's store holds of a counted binder and its endpoints'
roots `rl` and `ru`: three integers, the binder's no less than the lower and,
where the endpoints are ordered, at most the upper. The binder holds either
the lower endpoint's content or a value of its type `tl`, and in the second
case the loop writes neither endpoint. -/
structure Counts (h : HeaderInfo) (b : Counted) (a : ArrivalAt σ) (rl ru : String) (tl : σ.Ty) (ordered : Bool) :
    Prop where
  lowerAlone : h.summaries.any (·.1 == rl) = false
  upperAlone : h.summaries.any (·.1 == ru) = false
  contents : ∃ pl pu p bl sl zl bu su zu bz sz z, a.place rl = some pl ∧ a.place ru = some pu ∧
    a.place b.root = some p ∧ a.store.get? pl = some (.owned (.int bl sl zl)) ∧
    a.store.get? pu = some (.owned (.int bu su zu)) ∧ a.store.get? p = some (.owned (.int bz sz z)) ∧
    zl ≤ z ∧ (ordered = true → z ≤ zu) ∧
    (a.store.get? p = a.store.get? pl ∨
      typedHeld σ (.owned (.int bz sz z)) tl = true ∧ ∀ w ∈ h.writes, w.1 ≠ rl)

theorem headerCounts {derives : State σ → Obligation → Bool} (hd : DerivesSound σ derives) (hl : StateLaws σ)
    {entering : State σ} {h : HeaderInfo} {nexts : List (State σ)} (hwf : entering.WellFormed = true)
    (hwn : ∀ s ∈ nexts, s.WellFormed = true) (hf : h.formedIn entering nexts = true)
    (hk : h.keptByNexts entering nexts = true) {b : Counted} (hc : h.counted = some b) {rl ru vl vu : String}
    {tl : σ.Ty} (ok : CountedOk entering nexts h b rl ru vl vu tl) {input : State σ} {a : ArrivalAt σ}
    {v : SValuation} (ha : HeaderArrival σ entering h nexts input a v) :
    Counts h b a rl ru tl (derives entering (orderedEnds b)) := by
  have hend : h.endpoints = [b.lower, b.upper] := by
    unfold HeaderInfo.endpoints
    rw [hc]
    rfl
  have fl : entering.formal? rl = none := formal?_of_name ok.nameLower
  have fu : entering.formal? ru = none := formal?_of_name ok.nameUpper
  induction ha with
  | base a v hcov _ hb hsi hreads _ hfold _ =>
    obtain ⟨pl, hpl, hcl, htl⟩ := plain_agrees hcov fl ok.verLower
    obtain ⟨pu, hpu, hcu, htu⟩ := plain_agrees hcov fu ok.verUpper
    have hr := hreads v hcov
    rw [hend] at hr
    have held := heldAt_of_readsHeld hcov (constant_none_of_bindingsApart ok.apart) hr
    have ml : b.lower ∈ [b.lower, b.upper] := List.mem_cons_self
    have mu : b.upper ∈ [b.lower, b.upper] := List.mem_cons_of_mem _ List.mem_cons_self
    obtain ⟨dl, hgl⟩ := heldAt_content held ml ok.nameLower ok.verLower hpl
    obtain ⟨du, hgu⟩ := heldAt_content held mu ok.nameUpper ok.verUpper hpu
    obtain ⟨bl, sl, zl, rfl⟩ := int_of_range ok.range (htl _ _ hgl ok.tyLower)
    obtain ⟨bu, su, zu, rfl⟩ := int_of_range ok.range (htu _ _ hgu ok.tyUpper)
    obtain ⟨indices, hs⟩ := hsi
    obtain ⟨p, q, hp, hq, hpq⟩ := hb b hc
    have hq' : a.place rl = some q := by simpa [ok.nameLower] using hq
    rw [hpl] at hq'
    have hqp : pl = q := Option.some.inj hq'
    subst hqp
    refine ⟨not_summarized hs hpl hgl, not_summarized hs hpu hgu,
      ⟨pl, pu, p, bl, sl, zl, bu, su, zu, bl, sl, zl, hpl, hpu, hp, hgl, hgu, hpq.trans hgl, Int.le_refl _,
        fun ho => ?_, Or.inl hpq⟩⟩
    refine ends_ordered hd hcov hfold ho (List.all_eq_true.2 fun t ht => ?_)
      (evalVal_point hcov ok.nameLower ok.verLower hpl (hcl.symm.trans hgl) ok.tyLower)
      (evalVal_point hcov ok.nameUpper ok.verUpper hpu (hcu.symm.trans hgu) ok.tyUpper)
    refine List.all_eq_true.1 hr t ?_
    rcases List.mem_cons.1 ht with ht | ht
    · rw [ht]
      exact name_mem_valueReads ml ok.nameLower ok.verLower
    · rw [List.mem_singleton.1 ht]
      exact name_mem_valueReads mu ok.nameUpper ok.verUpper
  | next previous prev a st u v before hst hcov inputs hun hb hnb _ _ _ _ _ ih =>
    have parts := headerParts_of hl hf
    have rooted : ∀ e ∈ entering.known, ∀ x ∈ e.2.parameter :: e.2.params, ∃ ver, (x, ver) ∈ entering.roots :=
      fun e he x hx => (parts.params e he x hx).1
    obtain ⟨a0, v0, F⟩ := fromFirst rooted before
    have shares : SharesRoots entering st :=
      ⟨hwn _ hst, parts.known _ hst, parts.roots _ hst, fun e he x hx => (parts.params e he x hx).2.2 _ hst⟩
    -- No step of the loop writes an endpoint, so it holds what it held on entering the loop.
    have endpoint : ∀ {r ver : String} {q : Place}, entering.formal? r = none → entering.rootVer r = some ver →
        h.summaries.any (·.1 == r) = false → (∀ w ∈ h.writes, w.1 ≠ r) → prev.place r = some q →
        a.store.get? q = prev.store.get? q := by
      intro r ver q plain first alone unwritten place
      have mem := mem_of_lookup _ first
      have listed : patterns h r = [] := by
        unfold patterns
        rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
        exact fun w hw is => unwritten w hw (beq_iff_eq.1 is)
      have place0 : a0.place r = some q := (F.place r ⟨ver, mem⟩).symm.trans place
      exact (unwritten_held hl hwf hf hk (Or.inr hst) shares hcov (F.next rooted inputs hun) alone listed plain mem
        place0).trans (unwritten_held hl hwf hf hk (headerArrival_source before) (sharesRoots_of hwf hwn parts before)
          (headerArrival_covers before) F alone listed plain mem place0).symm
    obtain ⟨sl', su', pl, pu, p, bl, sl, zl, bu, su, zu, bz, sz, z, hpl, hpu, hp, hgl, hgu, hg, hlz, _, _⟩ := ih
    obtain ⟨p', bits, sg, z0, hp', hg0, hg1, ⟨ru', q, bu', su2, zu', hru, hq, hgq, hlt⟩, hnw⟩ := hnb b hc
    have e1 : p = p' := Option.some.inj (hp.symm.trans hp')
    subst e1
    have e2 : ru = ru' := Option.some.inj (ok.nameUpper.symm.trans hru)
    subst e2
    have e3 : pu = q := Option.some.inj (hpu.symm.trans hq)
    subst e3
    have e4 := hg.symm.trans hg0
    simp only [Option.some.injEq, Held.owned.injEq, Owned.int.injEq] at e4
    obtain ⟨rfl, rfl, rfl⟩ := e4
    have e5 := hgu.symm.trans hgq
    simp only [Option.some.injEq, Held.owned.injEq, Owned.int.injEq] at e5
    obtain ⟨rfl, rfl, rfl⟩ := e5
    have nl : ∀ w ∈ h.writes, w.1 ≠ rl := fun w hw he => (hnw w hw).1 (by rw [ok.nameLower, he])
    have nu : ∀ w ∈ h.writes, w.1 ≠ ru := fun w hw he => (hnw w hw).2 (by rw [ok.nameUpper, he])
    have placeB := hun.1 b.root (Or.inr ⟨b, hc, rfl⟩)
    have placeL := hun.1 rl (Or.inl ⟨vl, mem_of_lookup _ ok.verLower⟩)
    have placeU := hun.1 ru (Or.inl ⟨vu, mem_of_lookup _ ok.verUpper⟩)
    obtain ⟨p2, q2, hp2, hq2, heq⟩ := hb b hc
    have hq3 : a.place b.next = some q2 := by simpa using hq2
    have e6 : p = p2 := by
      rw [placeB] at hp2
      exact Option.some.inj (hp.symm.trans hp2)
    subst e6
    obtain ⟨hfn, ver, hvn, htn⟩ := ok.next st hst
    obtain ⟨p3, hp3, _, ht3⟩ := plain_agrees hcov hfn hvn
    have e7 : q2 = p3 := Option.some.inj (hq3.symm.trans hp3)
    subst e7
    refine ⟨sl', su', ⟨pl, pu, p, bl, sl, zl, bu, su, zu, bz, sz, z + 1, by rw [placeL]; exact hpl,
      by rw [placeU]; exact hpu, by rw [placeB]; exact hp,
      (endpoint fl ok.verLower sl' nl hpl).trans hgl, (endpoint fu ok.verUpper su' nu hpu).trans hgu, hg1, by omega, fun _ => by omega,
      Or.inr ⟨ht3 _ _ (heq.symm.trans hg1) htn, nl⟩⟩⟩

/-! ## The roots of the header's versions and summaries -/

/-- A root the loop neither writes nor summarizes keeps its version. -/
theorem headerSummaries_rootVer {entering : State σ} {h : HeaderInfo} {r : String}
    (hs : h.summaries.any (·.1 == r) = false) (hw : ∀ w ∈ h.writes, w.1 ≠ r) :
    (headerSummaries entering h).rootVer r = entering.rootVer r := by
  refine headerSummaries_inv (fun st => st.rootVer r = entering.rootVer r)
    (fun st name k ty h1 => (addNode_rootVer st name k ty r).trans h1)
    (fun st name sv ty h1 => (addValue_rootVer st name sv ty r).trans h1) (fun st r' ver hr h1 => ?_) rfl
  refine (setRoot_rootVer_ne st ver fun he => ?_).trans h1
  subst he
  rcases hr with hr | hr
  · unfold HeaderInfo.overlayRoots at hr
    obtain ⟨w, hm, he⟩ := List.mem_map.1 (List.mem_eraseDups.1 (List.mem_filter.1 hr).1)
    exact hw w hm he
  · rw [hs] at hr
    cases hr

theorem headerSummaries_hasRoot {entering : State σ} {h : HeaderInfo} {r : String}
    (h0 : (entering.rootVer r).isSome = true) : ((headerSummaries entering h).rootVer r).isSome = true := by
  refine headerSummaries_inv (fun st => (st.rootVer r).isSome = true)
    (fun st name k ty h1 => by rw [addNode_rootVer]; exact h1)
    (fun st name sv ty h1 => by rw [addValue_rootVer]; exact h1) (fun st r' ver _ h1 => ?_) h0
  by_cases he : r = r'
  · subst he
    rw [setRoot_rootVer_self]
    rfl
  · rw [setRoot_rootVer_ne st ver he]
    exact h1

/-- The type of a root's version is the one `versionType` gives the root. -/
theorem type_of_version {st : State σ} (w : WF st) {r ver : String} {ty : σ.Ty} (hv : st.rootVer r = some ver)
    (ht : st.tyOf ver = some ty) : st.versionType r [] = some ty := by
  obtain ⟨⟨nm, kind, t⟩, v, hn, hk⟩ := isVer_iff.1 (w.rootsVer (r, ver) (mem_of_lookup _ hv))
  have hk' : kind = .ver v := hk
  subst hk'
  have hn' : st.node? ver = some ⟨nm, .ver v, t⟩ := hn
  rw [tyOf_of_node? hn'] at ht
  unfold State.versionType
  rw [hv, Option.bind_some, hn']
  exact ht

/-- The header's versions and summaries give each root of the entering state
a version of the type it has there. -/
theorem summaries_typed (hl : StateLaws σ) {entering : State σ} {h : HeaderInfo} {nexts : List (State σ)}
    (hw : entering.WellFormed = true) (hf : h.formedIn entering nexts = true) {r ev : String} {ty : σ.Ty}
    (hv : entering.rootVer r = some ev) (ht : entering.tyOf ev = some ty) :
    ∃ sv, (headerSummaries entering h).rootVer r = some sv ∧ (headerSummaries entering h).tyOf sv = some ty := by
  have hm := headerSummaries_made hl (wellFormed_iff.1 hw) (headerOk_of hf)
  obtain ⟨sv, hsv⟩ := Option.isSome_iff_exists.1
    (headerSummaries_hasRoot (entering := entering) (h := h) (r := r) (by rw [hv]; rfl))
  refine ⟨sv, hsv, ?_⟩
  have hmem : (r, sv) ∈ (headerSummaries entering h).roots := mem_of_lookup _ hsv
  cases hs : h.summaries.any (·.1 == r) with
  | true =>
    obtain ⟨⟨r', ts⟩, hp, he⟩ := List.any_eq_true.1 hs
    have he' : r' = r := beq_iff_eq.1 he
    subst he'
    obtain ⟨ty', ht', hS⟩ := (HeaderSummary.summariesShape (HeaderSummary.headerFormed_of hf)).done _ _ hp
    obtain ⟨ev', hv', hty'⟩ := version_of_type ht'
    obtain rfl := Option.some.inj (hv.symm.trans hv')
    obtain rfl := Option.some.inj (ht.symm.trans hty')
    have h5 : sv = HeaderSummary.versionName h r' := hS.root _ hmem rfl
    rw [h5]
    exact tyOf_of_node? hS.version
  | false =>
    rcases Iterations.root_cases hw (Iterations.headerParts_of hl hf) hmem hs with
      ⟨_, hp⟩ | ⟨_, ev', ty', h1, h2, h3, h4⟩
    · have hn : ∀ x ∈ h.writes, x.1 ≠ r := by
        intro x hx he
        have h6 : x ∈ h.writes.filter (·.1 == r) := List.mem_filter.2 ⟨hx, beq_iff_eq.2 he⟩
        rw [List.map_eq_nil_iff.1 hp] at h6
        cases h6
      rw [headerSummaries_rootVer hs hn, hv] at hsv
      rw [← Option.some.inj hsv]
      exact hm.rooted.adds.kept.tyOf _ ht
    · have h6 : entering.tyOf ev = some ty' := by
        rw [Option.some.inj (hv.symm.trans h1)]
        exact h2
      obtain rfl := Option.some.inj (ht.symm.trans h6)
      have h5 : sv = HeaderSummary.versionName h r := h3
      rw [h5]
      exact tyOf_of_mem hm.wf.nodup h4

/-! ## The binder's value, version, name and facts -/

/-- `T` is `s` with the counted binder: its value and its version, of the
type `ty`, its name and root, and besides the facts of the value's type only
facts `P` holds of. `terms` gives the terms the two facts name the endpoints
by. -/
structure BinderAdded (s : State σ) (b : Counted) (ty : σ.Ty) (terms : String → Term) (P : Fact → Prop)
    (T : State σ) : Prop where
  nodes : T.nodes = ⟨b.ver, .ver (.value b.value), ty⟩ :: ⟨b.value, .val .own, ty⟩ :: s.nodes
  roots : T.roots = (b.root, b.ver) :: s.roots.filter (·.1 != b.root)
  names : T.names = (b.name, b.root) :: s.names.filter (·.1 != b.name)
  known : T.known = s.known
  joins : T.joins = s.joins
  terms : T.termOf = terms
  facts : ∀ f ∈ T.facts, f ∈ s.facts ∨ f.stated ∈ typeFacts σ b.value ty ∨ P f

theorem addFact_added {s T : State σ} {b : Counted} {ty : σ.Ty} {terms : String → Term} {P Q : Fact → Prop}
    (h : BinderAdded s b ty terms P T) (id : String) (r : Rel) (hP : ∀ f, P f → Q f)
    (hQ : ∀ f : Fact, f.source = .header → f.stated = .rel r → Q f) :
    BinderAdded s b ty terms Q (T.addFact id [] (.rel r) .header) := by
  refine ⟨(addFact_nodes _ _ _ _ _).trans h.nodes, (addFact_roots _ _ _ _ _).trans h.roots,
    (addFact_names _ _ _ _ _).trans h.names, (addFact_known _ _ _ _ _).trans h.known,
    (addFact_joins _ _ _ _ _).trans h.joins,
    (termOf_of_nodes (addFact_nodes _ _ _ _ _) (addFact_aliases _ _ _ _ _)).trans h.terms, fun f hf => ?_⟩
  rcases addFact_mem T id [] (.rel r) .header none hf with h1 | h1
  · rcases h.facts f h1 with h2 | h2 | h2
    · exact Or.inl h2
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (hP f h2))
  · subst h1
    exact Or.inr (Or.inr (hQ _ rfl rfl))

/-- The facts a header states of its counted binder. -/
def BinderFact (b : Counted) (terms : String → Term) (lo hi : String) (ordered : Bool) (f : Fact) : Prop :=
  f.source = .header ∧ (f.stated = .rel (.cmp .le (terms lo) (.name b.value)) ∨
    ordered = true ∧ f.stated = .rel (.cmp .le (.name b.value) (terms hi)))

theorem binderFacts_added {s T : State σ} {b : Counted} {ty : σ.Ty} {terms : String → Term}
    (h : BinderAdded s b ty terms (fun _ => False) T) (id1 id2 lo hi : String) (ordered : Bool) :
    BinderAdded s b ty terms (BinderFact b terms lo hi ordered) (
      let t := T.addFact id1 [] (.rel (.cmp .le (T.termOf lo) (.name b.value))) .header
      if ordered then t.addFact id2 [] (.rel (.cmp .le (.name b.value) (t.termOf hi))) .header else t) := by
  dsimp only
  have h1 : BinderAdded s b ty terms (BinderFact b terms lo hi ordered)
      (T.addFact id1 [] (.rel (.cmp .le (T.termOf lo) (.name b.value))) .header) :=
    addFact_added h id1 _ (fun _ hf => hf.elim) fun f h2 h3 => ⟨h2, Or.inl (by rw [h3, h.terms])⟩
  split
  · next ho =>
    exact addFact_added h1 id2 _ (fun _ hf => hf) fun f h2 h3 => ⟨h2, Or.inr ⟨ho, by rw [h3, h1.terms]⟩⟩
  · exact h1

/-- A state's binder is added over the values the endpoints' reads left. -/
theorem binderValue_added {s : State σ} {b : Counted} {ty : σ.Ty} (h1 : s.has b.value = false)
    (h2 : (s.addValue b.value .own ty).has b.ver = false) :
    ∃ terms, BinderAdded s b ty terms (fun _ => False)
      ({ ((s.addValue b.value .own ty).addNode b.ver (.ver (.value b.value)) ty).setRoot b.root b.ver with
        names := (b.name, b.root) ::
          (((s.addValue b.value .own ty).addNode b.ver (.ver (.value b.value)) ty).setRoot b.root b.ver).names.filter
            (·.1 != b.name) } : State σ) := by
  refine ⟨_, ⟨?_, ?_, ?_, ?_, ?_, rfl, fun f hf => ?_⟩⟩
  · show ((s.addValue b.value .own ty).addNode b.ver (.ver (.value b.value)) ty).nodes = _
    rw [addNode_nodes _ _ _ _ h2, addValue_new_nodes _ _ _ _ h1]
  · show (b.root, b.ver) :: ((s.addValue b.value .own ty).addNode b.ver (.ver (.value b.value)) ty).roots.filter
      (·.1 != b.root) = _
    rw [addNode_roots, addValue_roots]
  · show (b.name, b.root) :: ((s.addValue b.value .own ty).addNode b.ver (.ver (.value b.value)) ty).names.filter
      (·.1 != b.name) = _
    rw [addNode_names, addValue_names]
  · show ((s.addValue b.value .own ty).addNode b.ver (.ver (.value b.value)) ty).known = _
    rw [addNode_known, addValue_known]
  · show ((s.addValue b.value .own ty).addNode b.ver (.ver (.value b.value)) ty).joins = _
    rw [addNode_joins, addValue_joins]
  · have hf' : f ∈ ((s.addValue b.value .own ty).addNode b.ver (.ver (.value b.value)) ty).facts := hf
    rw [addNode_facts] at hf'
    rcases addValue_facts_mem s b.value .own ty hf' with h3 | h3
    · exact Or.inl h3
    · exact Or.inr (Or.inl h3.2.2.2)

/-- The names of a counted binder's value and version are new to the entering
state and to the header's versions and summaries. -/
theorem binder_new (hl : StateLaws σ) {entering : State σ} {h : HeaderInfo} {nexts : List (State σ)}
    (hw : entering.WellFormed = true) (hf : h.formedIn entering nexts = true) {b : Counted}
    (hc : h.counted = some b) : (entering.fresh b.value = true ∧ Unused (headerSummaries entering h) b.value) ∧
      (entering.fresh b.ver = true ∧ Unused (headerSummaries entering h) b.ver) ∧ b.ver ≠ b.value := by
  have ok := headerOk_of hf
  have ap := ok.apart
  have hm := headerSummaries_made hl (wellFormed_iff.1 hw) ok
  have hbn : binderNames h = [b.value, b.ver] := by
    unfold binderNames
    rw [hc]
    rfl
  have mv : b.value ∈ binderNames h := by
    rw [hbn]
    exact List.mem_cons_self
  have mr : b.ver ∈ binderNames h := by
    rw [hbn]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  have f1 := ok.freshBinder mv
  have f2 := ok.freshBinder mr
  refine ⟨⟨f1, hm.unused f1 (ap.binder _ mv).1 (ap.binder _ mv).2⟩,
    ⟨f2, hm.unused f2 (ap.binder _ mr).1 (ap.binder _ mr).2⟩, fun he => ?_⟩
  have hn := ap.binders
  rw [hbn, List.nodup_cons] at hn
  exact hn.1 (by rw [he]; exact List.mem_cons_self)

/-- The header's state with its counted binder, where the versions and
summaries cover an arrival whose store holds `dl` and `du` at the endpoints'
places: the reads of the endpoints leave a state `s` with a value of each
content, at the endpoints' type `tl`, and the binder is added to `s` at that
type. -/
theorem headerValues_counted (hl : StateLaws σ) (derives : State σ → Obligation → Bool) {entering : State σ}
    {h : HeaderInfo} {nexts : List (State σ)} (hw : entering.WellFormed = true)
    (hf : h.formedIn entering nexts = true) {b : Counted} (hc : h.counted = some b) {rl ru vl vu : String}
    {tl : σ.Ty} (cok : CountedOk entering nexts h b rl ru vl vu tl) {a : ArrivalAt σ} {w : SValuation}
    (hcov : CoversUnder σ (headerSummaries entering h) a w) {pl pu : Place} {dl du : Owned}
    (hpl : a.place rl = some pl) (hpu : a.place ru = some pu) (hgl : a.store.get? pl = some (.owned dl))
    (hgu : a.store.get? pu = some (.owned du)) :
    ∃ (s : State σ) (m : ReadMap) (lo hi : String) (svl svu : SVal) (terms : String → Term),
      ReadInv (headerSummaries entering h) a w (s, m) ∧ Unused s b.value ∧
      BinderAdded s b tl terms (BinderFact b terms lo hi (derives entering (orderedEnds b)))
        (headerValues σ derives entering h) ∧
      (⟨lo, .val svl, tl⟩ : SNode σ) ∈ s.nodes ∧ contentIn (evalAll σ w s) lo = some (.owned dl) ∧
      (⟨hi, .val svu, tl⟩ : SNode σ) ∈ s.nodes ∧ contentIn (evalAll σ w s) hi = some (.owned du) ∧
      typedHeld σ (.owned dl) tl = true := by
  have hm := headerSummaries_made hl (wellFormed_iff.1 hw) (headerOk_of hf)
  have hwH := hm.wf
  have hends : ∀ x rt v pt wt, entering.names.lookup x = some rt → entering.rootVer rt = some v →
      entering.tyOf v = some tl → a.place rt = some pt → a.store.get? pt = some (.owned wt) →
      ∃ sv, (headerSummaries entering h).names.lookup x = some rt ∧
        (headerSummaries entering h).rootVer rt = some sv ∧ (headerSummaries entering h).tyOf sv = some tl ∧
        contentIn (evalAll σ w (headerSummaries entering h)) sv = some (.owned wt) ∧
        typedHeld σ (.owned wt) tl = true := by
    intro x rt v pt wt hx hv ht hp hg
    have hx' : (headerSummaries entering h).names.lookup x = some rt := by
      rw [hm.rooted.names]
      exact hx
    obtain ⟨sv, h1, h2⟩ := summaries_typed hl hw hf hv ht
    obtain ⟨p1, hp1, hg1, ht1⟩ := plain_agrees hcov (formal?_of_name hx') h1
    have hpp : p1 = pt := Option.some.inj (hp1.symm.trans hp)
    subst hpp
    exact ⟨sv, hx', h1, h2, hg1.symm.trans hg, ht1 _ _ hg h2⟩
  obtain ⟨sl, l1, l2, l3, l4, l5⟩ := hends _ _ _ _ _ cok.nameLower cok.verLower cok.tyLower hpl hgl
  obtain ⟨su, u1, u2, u3, u4, u5⟩ := hends _ _ _ _ _ cok.nameUpper cok.verUpper cok.tyUpper hpu hgu
  have ml : b.lower ∈ [b.lower, b.upper] := List.mem_cons_self
  have mu : b.upper ∈ [b.lower, b.upper] := List.mem_cons_of_mem _ List.mem_cons_self
  have hR := valuesFor_reads hl hwH hcov [b.lower, b.upper] (by
    intro x hx rt ver h1 h2
    rcases List.mem_cons.1 hx with hx | hx
    · rw [hx, l1] at h1
      rw [← Option.some.inj h1, l2] at h2
      rw [← Option.some.inj h2]
      exact ⟨tl, _, l3, l4, inTypeRange_of_typedHeld l5⟩
    · rw [List.mem_singleton.1 hx, u1] at h1
      rw [← Option.some.inj h1, u2] at h2
      rw [← Option.some.inj h2]
      exact ⟨tl, _, u3, u4, inTypeRange_of_typedHeld u5⟩)
  have hE := valuesFor_empty hl hwH [b.lower, b.upper]
  have nl := valuesFor_named hl hwH (ev := fun _ => none) (us := some []) ml l1 l2
  have nu := valuesFor_named hl hwH (ev := fun _ => none) (us := some []) mu u1 u2
  generalize hRe : (headerSummaries entering h).valuesFor [b.lower, b.upper] (fun _ => none) (some []) = R
    at hR hE nl nu
  obtain ⟨s, m⟩ := R
  have hsw : WF s := hR.wf
  obtain ⟨lo, hlo⟩ := Option.isSome_iff_exists.1 nl
  obtain ⟨hi, hhi⟩ := Option.isSome_iff_exists.1 nu
  have hlo' : m.name b.lower = some lo := hlo
  have hhi' : m.name b.upper = some hi := hhi
  obtain ⟨r1, ver1, t1, sv1, d1, n1, v1, ty1, c1, m1, k1⟩ := hR.value _ _ hlo
  obtain ⟨r2, ver2, t2, sv2, d2, n2, v2, ty2, c2, m2, k2⟩ := hR.value _ _ hhi
  obtain rfl := Option.some.inj (l1.symm.trans n1)
  obtain rfl := Option.some.inj (l2.symm.trans v1)
  obtain rfl := Option.some.inj (l3.symm.trans ty1)
  obtain rfl := Option.some.inj (l4.symm.trans c1)
  obtain rfl := Option.some.inj (u1.symm.trans n2)
  obtain rfl := Option.some.inj (u2.symm.trans v2)
  obtain rfl := Option.some.inj (u3.symm.trans ty2)
  obtain rfl := Option.some.inj (u4.symm.trans c2)
  have htlo : s.tyOf lo = some tl := tyOf_of_mem hsw.nodup m1
  obtain ⟨⟨f1, hv0⟩, ⟨f2, hv1⟩, hne⟩ := binder_new hl hw hf hc
  have w1 : Unused s b.value := hE.unused _ (fresh_parts f1).2.2.1 hv0
  have w2 : Unused s b.ver := hE.unused _ (fresh_parts f2).2.2.1 hv1
  obtain ⟨terms, hA⟩ := binderValue_added (b := b) (ty := tl) w1.new (w2.addValue hne .own tl).new
  have hB := binderFacts_added hA (h.name ++ " binder lower") (h.name ++ " binder upper") lo hi
    (derives entering (orderedEnds b))
  refine ⟨s, m, lo, hi, sv1, sv2, terms, hR, w1, ?_, m1, k1, m2, k2, l5⟩
  unfold headerValues
  dsimp only
  rw [hc]
  dsimp only
  rw [hRe]
  dsimp only
  rw [hlo', hhi']
  dsimp only
  rw [htlo]
  exact hB

theorem evalRel_le {f : RelFrame σ.toRelSetting} {s t : Term} {x y : Int}
    (hs : evalVal σ.toRelSetting f s = some (.int x)) (ht : evalVal σ.toRelSetting f t = some (.int y))
    (h : x ≤ y) : evalRel σ.toRelSetting f (.cmp .le s t) = some true := by
  simp [evalRel, hs, ht, Cmp.eval, h]

/-- The new version replaces the binder's old root agreement. If it
has an entry snapshot, that snapshot must still hold at its home. -/
theorem binder_at (hl : StateLaws σ) {s T : State σ} {a : ArrivalAt σ} {w : SValuation} {b : Counted}
    {lo hi : String} {ty tl tu : σ.Ty} {terms : String → Term} {ordered : Bool} (hw : s.WellFormed = true)
    (hw' : T.WellFormed = true) (hA : BinderAdded s b ty terms (BinderFact b terms lo hi ordered) T)
    (h1 : s.has b.value = false) (e1 : ∀ y, b.value ≠ entryVerName y) (e2 : ∀ y, b.ver ≠ entryVerName y)
    (hknown : ∀ e ∈ s.known, e.1 ≠ b.root)
    {svl svu : SVal}
    (hlo : (⟨lo, .val svl, tl⟩ : SNode σ) ∈ s.nodes) (hhi : (⟨hi, .val svu, tu⟩ : SNode σ) ∈ s.nodes)
    {bl bu bz : Nat} {sl su sz : Bool} {zl zu z : Int}
    (hcl : contentIn (evalAll σ w s) lo = some (.owned (.int bl sl zl)))
    (hcu : contentIn (evalAll σ w s) hi = some (.owned (.int bu su zu))) {p : Place}
    (hp : a.place b.root = some p) (hg : a.store.get? p = some (.owned (.int bz sz z)))
    (ht : typedHeld σ (.owned (.int bz sz z)) ty = true) (hlz : zl ≤ z) (hzu : ordered = true → z ≤ zu)
    (hc : CoversExcept σ s a w (· == b.root))
    (snapshot : s.has (entryVerName b.root) = true →
      a.entry.get? p = contentIn (evalAll σ w s) (entryVerName b.root) ∧
      ∀ h ty, a.entry.get? p = some h → s.tyOf (entryVerName b.root) = some ty → typedHeld σ h ty = true) :
    CoversUnder σ T a (w.supply [(b.value, some (.owned (.int bz sz z)))]) := by
  have hfresh : ∀ n ∈ s.nodes, List.lookup n.name [(b.value, some (Held.owned (.int bz sz z)))] = none := by
    intro n hn
    have hne : n.name ≠ b.value := by
      intro he
      rw [← he, has_of_mem hn] at h1
      cases h1
    rw [List.lookup_cons, beq_eq_false_iff_ne.2 hne]
    rfl
  have hev := evalAll_supply w s _ hfresh
  have hown : (w.supply [(b.value, some (Held.owned (.int bz sz z)))]).own b.value = some (.owned (.int bz sz z)) :=
    supply_own w (by simp)
  have took : (w.supply [(b.value, some (.owned (.int bz sz z)))]).took = a.took := hc.1
  have places : (w.supply [(b.value, some (.owned (.int bz sz z)))]).place = a.place := hc.2.1
  generalize w.supply [(b.value, some (Held.owned (.int bz sz z)))] = w' at hev hown took places ⊢
  rw [← hev] at hcl hcu snapshot
  have hsub : ∀ n ∈ s.nodes, n ∈ T.nodes := by
    intro n hn
    rw [hA.nodes]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hn)
  have nval : (⟨b.value, .val .own, ty⟩ : SNode σ) ∈ T.nodes := by
    rw [hA.nodes]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  have nver : (⟨b.ver, .ver (.value b.value), ty⟩ : SNode σ) ∈ T.nodes := by
    rw [hA.nodes]
    exact List.mem_cons_self
  have cval : contentIn (evalAll σ w' T) b.value = some (.owned (.int bz sz z)) := by
    have h2 : contentIn (evalAll σ w' T) b.value =
        Option.filter (fun h => inTypeRange σ h ty) (w'.own b.value) := node_content hw' w' nval
    rw [h2, hown]
    exact filter_some_of (inTypeRange_of_typedHeld ht)
  have cver : contentIn (evalAll σ w' T) b.ver = some (.owned (.int bz sz z)) := by
    have h2 : contentIn (evalAll σ w' T) b.ver = contentIn (evalAll σ w' T) b.value := node_content hw' w' nver
    rw [h2, cval]
  have hentryT : ∀ x, T.has (entryVerName x) = true → s.has (entryVerName x) = true := by
    intro x hx
    obtain ⟨n, hn, he⟩ := node_of_has hx
    rw [hA.nodes] at hn
    rcases List.mem_cons.1 hn with hn | hn
    · rw [hn] at he
      exact absurd he (e2 x)
    rcases List.mem_cons.1 hn with hn | hn
    · rw [hn] at he
      exact absurd he (e1 x)
    · rw [← he]
      exact has_of_mem hn
  have hformal : ∀ r, T.formal? r = s.formal? r := fun r => by
    rw [formal?_known hw' r, formal?_known hw r, hA.known]
  have hbroot : s.formal? b.root = none := by
    cases hf : s.formal? b.root with
    | none => rfl
    | some d => exact absurd rfl (hknown _ (known_of_formal hf))
  have hx := evalVal_node hw' nval rfl cval a.entry a.store a.history
  have hxl := evalVal_termOf hw' (hsub _ hlo) rfl ((content_sub w' hw hw' hsub _ hlo).trans hcl)
    a.entry a.store a.history
  have hxu := evalVal_termOf hw' (hsub _ hhi) rfl ((content_sub w' hw hw' hsub _ hhi).trans hcu)
    a.entry a.store a.history
  rw [hA.terms] at hxl hxu
  have facts : FactsHold σ s w' a.entry a.store a.history := by
    intro fact mem active
    rw [hev]
    exact hc.2.2.2.2 fact mem (by
      unfold SValuation.holds at active ⊢
      rw [hc.1, ← took]
      exact active)
  refine ⟨took, places, ?_, fun r hr => ?_, factsHold_grow w' hw hw' hsub facts (fun f hf => ?_)⟩
  · intro e he hold
    rw [hA.joins] at he
    unfold SValuation.holds at hold
    rw [took, ← hc.1] at hold
    rw [took, ← hc.1]
    exact hc.2.2.1 e he hold
  · rw [hA.roots] at hr
    rcases List.mem_cons.1 hr with hr | hr
    · subst hr
      refine ⟨p, hp, ?_⟩
      unfold RootAgreement
      dsimp only
      rw [hformal, hbroot]
      refine ⟨hg.trans cver.symm, fun h ty' hh hty => ?_, fun hh => ?_⟩
      · rw [tyOf_of_mem (wf_parts hw').1 nver] at hty
        rw [hg] at hh
        rw [← Option.some.inj hh, ← Option.some.inj hty]
        exact ht
      · have hh0 := hentryT _ hh
        obtain ⟨h4, h5⟩ := snapshot hh0
        rw [content_cases w' hw hw' hsub (Or.inl hh0), tyOf_cases hw hw' hsub (Or.inl hh0)]
        exact ⟨h4, h5⟩
    · have hr' := (List.mem_filter.1 hr).1
      obtain ⟨p', hp', hag⟩ := hc.2.2.2.1 r hr' (by
        simpa using (List.mem_filter.1 hr).2)
      rw [← hev] at hag
      exact ⟨p', hp', rootAgreement_grow w' hw hw' hsub hentryT (hformal r.1) hr' hag⟩
  · rcases hA.facts f hf with h2 | h2 | ⟨h2, h3⟩
    · exact Or.inl h2
    · exact Or.inr (typeFact_true hl hw' a nval rfl (by rw [cval]; rfl) h2)
    · have hs : f.source ≠ .type := by
        rw [h2]
        intro he
        cases he
      rcases h3 with h3 | ⟨ho, h3⟩
      · exact Or.inr (relFact_true h3 hs (by rw [h2]; decide) (evalRel_le hxl hx hlz))
      · exact Or.inr (relFact_true h3 hs (by rw [h2]; decide) (evalRel_le hx hxu (hzu ho)))

/-- The state with the counted binder covers the arrival under the valuation
that gives the binder's value what the store holds at its place. -/
theorem binder_covers (hl : StateLaws σ) {s T : State σ} {a : ArrivalAt σ} {w : SValuation} {b : Counted}
    {lo hi : String} {ty tl tu : σ.Ty} {terms : String → Term} {ordered : Bool} (hw : s.WellFormed = true)
    (hw' : T.WellFormed = true) (hA : BinderAdded s b ty terms (BinderFact b terms lo hi ordered) T)
    (h1 : s.has b.value = false) (e1 : ∀ y, b.value ≠ entryVerName y) (e2 : ∀ y, b.ver ≠ entryVerName y)
    (hknown : ∀ e ∈ s.known, e.1 ≠ b.root)
    (hentry : s.has (entryVerName b.root) = true → (s.rootVer b.root).isSome = true) {svl svu : SVal}
    (hlo : (⟨lo, .val svl, tl⟩ : SNode σ) ∈ s.nodes) (hhi : (⟨hi, .val svu, tu⟩ : SNode σ) ∈ s.nodes)
    {bl bu bz : Nat} {sl su sz : Bool} {zl zu z : Int}
    (hcl : contentIn (evalAll σ w s) lo = some (.owned (.int bl sl zl)))
    (hcu : contentIn (evalAll σ w s) hi = some (.owned (.int bu su zu))) {p : Place}
    (hp : a.place b.root = some p) (hg : a.store.get? p = some (.owned (.int bz sz z)))
    (ht : typedHeld σ (.owned (.int bz sz z)) ty = true) (hlz : zl ≤ z) (hzu : ordered = true → z ≤ zu)
    (hc : CoversUnder σ s a w) :
    CoversUnder σ T a (w.supply [(b.value, some (.owned (.int bz sz z)))]) := by
  refine binder_at hl hw hw' hA h1 e1 e2 hknown hlo hhi hcl hcu hp hg ht hlz hzu
    ⟨hc.1, hc.2.1, hc.2.2.1, fun r hr _ => hc.2.2.2.1 r hr, hc.2.2.2.2⟩ ?_
  intro hh
  obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.1 (hentry hh)
  obtain ⟨p', hp', hag⟩ := hc.2.2.2.1 (b.root, v0) (mem_of_lookup _ hv0)
  have hbroot : s.formal? b.root = none := by
    cases hf : s.formal? b.root with
    | none => rfl
    | some d => exact absurd rfl (hknown _ (known_of_formal hf))
  unfold RootAgreement at hag
  dsimp only at hag hp'
  rw [hbroot] at hag
  rw [Option.some.inj (hp.symm.trans hp')]
  exact hag.2.2 hh

theorem keeps_refl {entering : State σ} {h : HeaderInfo} {w : SValuation} :
    KeepsHeaderValues σ entering h w w := by
  unfold KeepsHeaderValues
  exact ⟨rfl, rfl, fun _ _ => rfl⟩

/-- A content supplied at a name the entering state and the header do not
have keeps their values. -/
theorem keeps_supply {entering : State σ} {h : HeaderInfo} {w : SValuation} {x : String} (c : Option Held)
    (h1 : entering.has x = false) (h2 : (headerSummaries entering h).has x = false) :
    KeepsHeaderValues σ entering h w (w.supply [(x, c)]) := by
  have hne : ∀ {st : State σ} {y : String}, st.has x = false → st.has y = true →
      List.lookup y [(x, c)] = none := by
    intro st y hx hy
    have : y ≠ x := by
      intro he
      rw [he, hx] at hy
      cases hy
    rw [List.lookup_cons, beq_eq_false_iff_ne.2 this]
    rfl
  unfold KeepsHeaderValues
  refine ⟨evalAll_supply w entering _ fun n hn => hne h1 (has_of_mem hn),
    evalAll_supply w _ _ fun n hn => hne h2 (has_of_mem hn), fun y hy => ?_⟩
  simp [SValuation.supply, hne h2 hy]

end HeaderBinder
end StateProof

open StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend StateProof.HeaderBinder

theorem headerBinderCovered : HeaderBinderCovered := by
  intro σ derives entering h nexts input a v w hd harr _ hcov
  obtain ⟨hl, hw, hwn, hf, hlist, ha⟩ := harr
  have w0 := wellFormed_iff.1 hw
  have ok := headerOk_of hf
  have hm := headerSummaries_made hl w0 ok
  have hwT := (headerValues_wf hl derives w0 ok).2.wellFormed
  cases hc : h.counted with
  | none =>
    have he : headerValues σ derives entering h = headerSummaries entering h := by
      unfold headerValues
      dsimp only
      rw [hc]
    rw [he]
    exact ⟨w, hcov, keeps_refl⟩
  | some b =>
    obtain ⟨rl, ru, vl, vu, tl, cok⟩ := countedOk_of hl hf hc
    obtain ⟨_, _, pl, pu, p, bl, sl, zl, bu, su, zu, bz, sz, z, hpl, hpu, hp, hgl, hgu, hg, hlz, hzu, hty⟩ :=
      headerCounts hd hl hw hwn hf hlist hc cok ha
    obtain ⟨s, m, lo, hi, svl, svu, terms, hR, u1, hB, m1, k1, m2, k2, htl⟩ :=
      headerValues_counted hl derives hw hf hc cok hcov hpl hpu hgl hgu
    have hsw : WF s := hR.wf
    have hkept : Kept (headerSummaries entering h) s := hR.kept
    have hsc : CoversUnder σ s a w := hR.covers
    obtain ⟨⟨f1, hv0⟩, ⟨f2, _⟩, _⟩ := binder_new hl hw hf hc
    have htz : typedHeld σ (.owned (.int bz sz z)) tl = true := by
      rcases hty with he | ⟨he, _⟩
      · rw [hg, hgl] at he
        rw [Option.some.inj he]
        exact htl
      · exact he
    refine ⟨w.supply [(b.value, some (.owned (.int bz sz z)))], ?_, keeps_supply _ (fresh_parts f1).1 hv0.new⟩
    refine binder_covers hl hsw.wellFormed hwT hB u1.new (fresh_ne_entry f1) (fresh_ne_entry f2)
      (fun e he => ok.binder b hc e ?_) (fun he => ?_) m1 m2 k1 k2 hp hg htz hlz hzu hsc
    · rw [hkept.known, hm.rooted.known] at he
      exact he
    · have h1 : entering.has (entryVerName b.root) = true := by
        rcases hm.new _ (hkept.entry _ he) with h1 | h1 | h1
        · exact h1
        · exact absurd rfl (fresh_ne_entry (ok.freshVersion h1.1) b.root)
        · rcases List.mem_append.1 h1 with h1 | h1
          · exact absurd rfl (fresh_ne_entry (ok.freshInput h1) b.root)
          · exact absurd rfl (fresh_ne_entry (ok.freshSummary h1) b.root)
      have h2 := headerSummaries_hasRoot (h := h) (cok.entry h1)
      unfold State.rootVer at h2 ⊢
      rw [hkept.roots]
      exact h2

end Kernel
