import Whitefoot.StateProof.Header
import Whitefoot.StateProof.Extend.Header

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
- `binder_covers` adds the binder's value, its version, its name and the two
  facts, over the valuation with the binder's content supplied.
-/

namespace Kernel
namespace StateProof
namespace HeaderBinder

open Growing ValueActs Extend

variable {σ : StateSetting}

/-! ## The name of a whole read gives its version -/

/-- The text of a component of a read's name encodes each character by one
of its own, which begins with no delimiter of a path. -/
theorem readComponent_code : ∃ f : Char → List Char, (∀ x, (readComponent x).toList = x.toList.flatMap f) ∧
    (∀ c, ∃ d t, f c = d :: t ∧ d ≠ '.' ∧ d ≠ '@' ∧ d ≠ '[') ∧
    ∀ c c' r r', f c ++ r = f c' ++ r' → c = c' ∧ r = r' := by
  refine ⟨_, fun x => String.toList_ofList, fun c => ?_, fun c c' r r' h => ?_⟩
  · split
    all_goals refine ⟨_, _, rfl, ?_, ?_, ?_⟩
    all_goals first
      | decide
      | assumption
  · split at h <;> split at h <;> first
      | (simp_all; done)
      | (simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
         obtain ⟨h1, _⟩ := h
         subst h1
         simp_all
         done)

theorem code_inj {f : Char → List Char} (hd : ∀ c, ∃ d t, f c = d :: t ∧ d ≠ '.' ∧ d ≠ '@' ∧ d ≠ '[')
    (hi : ∀ c c' r r', f c ++ r = f c' ++ r' → c = c' ∧ r = r') {r : List Char}
    (hr : r = [] ∨ ∃ d t, r = d :: t ∧ (d = '.' ∨ d = '@' ∨ d = '[')) :
    ∀ a b : List Char, a.flatMap f = b.flatMap f ++ r → a = b ∧ r = []
  | [], [], h => ⟨rfl, by simpa using h.symm⟩
  | [], c :: b, h => by
    obtain ⟨d, t, hc, _⟩ := hd c
    simp [hc] at h
  | c :: a, [], h => by
    obtain ⟨d, t, hc, h1, h2, h3⟩ := hd c
    have h' : d :: (t ++ a.flatMap f) = r := by simpa [hc] using h
    rcases hr with hr | ⟨e, u, hr, he⟩
    · rw [hr] at h'
      cases h'
    · rw [hr] at h'
      have hde : d = e := (List.cons.inj h').1
      rw [← hde] at he
      rcases he with he | he | he
      · exact absurd he h1
      · exact absurd he h2
      · exact absurd he h3
  | c :: a, c' :: b, h => by
    rw [List.flatMap_cons, List.flatMap_cons, List.append_assoc] at h
    obtain ⟨h1, h2⟩ := hi _ _ _ _ h
    obtain ⟨h3, h4⟩ := code_inj hd hi hr a b h2
    exact ⟨by rw [h1, h3], h4⟩

/-- The text of a path of one step or more begins with a delimiter. -/
theorem pathKey_head : ∀ p : SPath, (SPath.key p).toList = [] ∧ p = [] ∨
    ∃ d t, (SPath.key p).toList = d :: t ∧ (d = '.' ∨ d = '@' ∨ d = '[')
  | [] => Or.inl ⟨by unfold SPath.key; rw [String.toList_join]; rfl, rfl⟩
  | s :: p => by
    refine Or.inr ?_
    have hk : (SPath.key (s :: p)).toList = s.key.toList ++ (p.map SStep.key).flatMap String.toList := by
      unfold SPath.key
      rw [String.toList_join, List.map_cons, List.flatMap_cons]
    rw [hk]
    have h1 : ".".toList = ['.'] := by decide
    have h2 : "@".toList = ['@'] := by decide
    have h3 : "[".toList = ['['] := by decide
    cases s with
    | field f =>
      refine ⟨'.', (readComponent f).toList ++ (p.map SStep.key).flatMap String.toList, ?_, Or.inl rfl⟩
      unfold SStep.key
      rw [String.toList_append, h1]
      rfl
    | payload v f =>
      refine ⟨'@', (readComponent v).toList ++ ".".toList ++ (readComponent f).toList ++
        (p.map SStep.key).flatMap String.toList, ?_, Or.inr (Or.inl rfl)⟩
      unfold SStep.key
      rw [String.toList_append, String.toList_append, String.toList_append, h2]
      rfl
    | index i =>
      refine ⟨'[', (readComponent i).toList ++ "]".toList ++ (p.map SStep.key).flatMap String.toList, ?_,
        Or.inr (Or.inr rfl)⟩
      unfold SStep.key
      rw [String.toList_append, String.toList_append, h3]
      rfl

/-- The name of a whole version's read is that of no other read. -/
theorem wholeName_inj {ver u : String} {q : SPath} (h : versionReadName ver [] = versionReadName u q) :
    ver = u ∧ q = [] := by
  obtain ⟨f, hf, hd, hi⟩ := readComponent_code
  have h1 := congrArg String.toList h
  rw [versionReadName_toList, versionReadName_toList, hf, hf] at h1
  have h2 := (List.cons.inj (List.cons.inj h1).2).2
  have h0 : (SPath.key []).toList = [] := by
    unfold SPath.key
    rw [String.toList_join]
    rfl
  rw [h0, List.append_nil] at h2
  have hr : (SPath.key q).toList = [] ∨ ∃ d t, (SPath.key q).toList = d :: t ∧ (d = '.' ∨ d = '@' ∨ d = '[') := by
    rcases pathKey_head q with hq | hq
    · exact Or.inl hq.1
    · exact Or.inr hq
  obtain ⟨h3, h4⟩ := code_inj hd hi hr _ _ h2
  refine ⟨String.toList_inj.1 h3, ?_⟩
  rcases pathKey_head q with hq | ⟨d, t, hq, _⟩
  · exact hq.2
  · rw [h4] at hq
    cases hq

theorem readKey_ne_entry (st : State σ) (ver : String) (p : SPath) (y : String) :
    st.readKey ver p ≠ entryVerName y := by
  unfold State.readKey
  dsimp only
  split
  · refine unused_ne_entry st [] (c := 'r')
      (cs := ['e', 'a', 'd', ' '] ++ (versionReadName ver (p.canonical st.canon)).toList) ?_ (by decide) y
    unfold State.alternateReadName
    rw [String.toList_append, show "read ".toList = ['r', 'e', 'a', 'd', ' '] by decide]
    rfl
  · intro he
    have h1 := congrArg String.toList he
    rw [versionReadName_toList, entryVerName, String.toList_append,
      show "entry ".toList = ['e', 'n', 't', 'r', 'y', ' '] by decide] at h1
    exact absurd (List.cons.inj h1).1 (by decide)

/-- A node that already has the name a whole version's read is given is that
read. -/
theorem readKey_has {st : State σ} (w : WF st) {ver : String} (h : st.has (st.readKey ver []) = true) :
    ∃ ty, (⟨st.readKey ver [], .val (.read ver []), ty⟩ : SNode σ) ∈ st.nodes := by
  have hk : st.readKey ver [] = versionReadName ver [] := by
    unfold State.readKey at h ⊢
    dsimp only at h ⊢
    split
    · next hc =>
      rw [ite_eq_left hc, (unused_apart st _ []).2.1] at h
      cases h
    · rfl
  obtain ⟨n, hn, he⟩ := node_of_has h
  have hr := w.named n hn
  unfold readNamed at hr
  obtain ⟨name, kind, ty⟩ := n
  have he' : name = st.readKey ver [] := he
  subst he'
  dsimp only at hr
  rw [hk, versionReadName_v, Bool.not_true, Bool.false_or] at hr
  cases kind with
  | ver v => cases hr
  | val sv =>
    cases sv with
    | read u q =>
      obtain ⟨h1, h2⟩ := wholeName_inj (beq_iff_eq.1 hr)
      subst h1
      subst h2
      exact ⟨ty, hn⟩
    | _ => cases hr

/-! ## The read of a whole version -/

/-- A value that holds a whole version's read has the version's content. -/
theorem holdsRead_whole {T : State σ} (hw : T.WellFormed = true) {v : SValuation} {ver : String} {n : SNode σ}
    {hd : Held} (hn : n ∈ T.nodes) (h : HoldsRead T ver [] n) (hv : contentIn (evalAll σ v T) ver = some hd)
    (hin : inTypeRange σ hd n.ty = true) : contentIn (evalAll σ v T) n.name = some hd := by
  rcases h with h | ⟨_, m, hm, hname, hk⟩
  · have h1 : nodeContent σ v (evalAll σ v T) T.tyOf n = some hd := by
      obtain ⟨nm, kind, ty⟩ := n
      cases h
      exact hv
    rw [node_content hw v hn, evalNode_val h, h1]
    exact filter_some_of hin
  · rw [← hname, node_content hw v hm] at hv
    obtain ⟨nm, kind, ty⟩ := m
    cases hk
    exact hv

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
  have R := readVer_wf hl w (readKey_name hl w ver []) hver (fun i hi => by cases hi)
  have h1 : (st.tyOf ver).bind (fun t => pathTy σ t (SPath.canonical [] st.canon)) = some ty := by
    rw [hty]
    rfl
  have hwT := R.wf.wellFormed
  have hsub := R.quiet.adds.nodes
  have hconT : contentIn (evalAll σ v (st.readVer (st.readKey ver []) ver [])) ver = some hd := by
    rw [content_cases v hw hwT hsub (Or.inl (has_of_isVer hver))]
    exact hcon
  cases hh : st.has (st.readKey ver []) with
  | false =>
    have S := readVer_spec hl (readable_of_wf hw) hh (readKey_name hl w ver []).free
      (readKey_ne_entry st ver []) ver []
    obtain ⟨n, hn, hname, hnt, ⟨sv, hk⟩, hr⟩ :=
      readVer_found hl (readable_of_wf hw) hh (readKey_name hl w ver []).free h1
    have hcn := holdsRead_whole hwT hn hr hconT (by rw [hnt]; exact hin)
    rw [hname] at hcn
    refine ⟨S.kept, S.sub, readSpec_covers hl hw hwT S (by rw [hcn]; rfl) hc, ⟨sv, ?_⟩, hcn⟩
    obtain ⟨nm, kind, nty⟩ := n
    cases hk
    have h2 : nm = _ := hname
    have h3 : nty = ty := hnt
    rw [← h2, ← h3]
    exact hn
  | true =>
    obtain ⟨ty', hn⟩ := readKey_has w hh
    have hty' : ty' = ty := by
      have hk : (st.isVer ver && ((st.tyOf ver).bind fun t => pathTy σ t []).any fun t => σ.sameTy t ty') = true :=
        w.kinds _ hn
      rw [hty, Bool.and_eq_true] at hk
      exact (hl.same_ty _ _ hk.2).symm
    subst hty'
    have hcan := R.wf.canon (has_of_sub hsub hh)
    have hcn := holdsRead_whole hwT (hsub _ hn) (Or.inl rfl) hconT hin
    have S : Kept st (st.readVer (st.readKey ver []) ver []) ∧
        ∀ f ∈ (st.readVer (st.readKey ver []) ver []).facts, f ∈ st.facts ∨
          ∃ n ∈ st.nodes, (∃ sv, n.kind = .val sv) ∧ HoldsRead st ver [] n ∧ n.ty = ty' ∧
            f.stated ∈ typeFacts σ n.name n.ty := by
      rw [readVer_eq, h1]
      dsimp only
      cases h2 : olderRead st ver (SPath.canonical [] st.canon) ty' with
      | none =>
        have he : st.addValue (st.readKey ver []) (.read ver (SPath.canonical [] st.canon)) ty' = st := by
          unfold State.addValue
          rw [ite_eq_left hh]
        dsimp only
        rw [he]
        exact ⟨Kept.refl st, fun _ hf => Or.inl hf⟩
      | some y =>
        obtain ⟨n, hn2, hny, hnt, hk2, hr2⟩ := olderRead_spec hl (readable_of_wf hw) h2
        have he : st.alias (st.readKey ver []) y = st := by
          unfold State.alias
          rw [hh, Bool.or_true]
          rfl
        dsimp only
        rw [he]
        refine ⟨addTypeFacts_kept _ _ _ _, fun f hf => ?_⟩
        rcases addTypeFacts_mem _ _ _ _ hf with h3 | h3
        · exact Or.inl h3
        · exact Or.inr ⟨n, hn2, hk2, hr2, hnt.symm, by rw [hny, ← hnt]; exact h3.2.2.2⟩
    refine ⟨S.1, hsub, kept_covers hw hwT hsub S.1 (fun f hf => ?_) hc, ⟨.read ver [], ?_⟩, ?_⟩
    · rcases S.2 f hf with h3 | ⟨n, hn2, ⟨sv, hk2⟩, hr2, hnt, hs⟩
      · exact Or.inl h3
      · refine Or.inr (typeFact_true hl hwT a (hsub n hn2) hk2 ?_ hs)
        rw [holdsRead_whole hwT (hsub n hn2) (holdsRead_sub hsub hr2) hconT (by rw [hnt]; exact hin)]
        rfl
    · rw [hcan]
      exact hsub _ hn
    · rw [hcan]
      exact hcn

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
  cases hsg : (st.readInto (st.readKey ver []) r []).readsTarget (st.readKey ver []) <;>
    simp [State.valueReads, hl, hv, hsg]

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

/-- Endpoints a sound derivation orders in a state are ordered at an arrival
it covers. -/
theorem ends_ordered {derives : State σ → Obligation → Bool} (hd : DerivesSound σ derives) {st : State σ}
    {a : ArrivalAt σ} {v : SValuation} {b : Counted} {zl zu : Int} (hc : CoversUnder σ st a v)
    (h : derives st (orderedEnds b) = true)
    (hr : frameReads σ (pointFrame σ st v a) [.name b.lower, .name b.upper] = true)
    (hlo : evalVal σ.toRelSetting (pointFrame σ st v a) (.name b.lower) = some (.int zl))
    (hhi : evalVal σ.toRelSetting (pointFrame σ st v a) (.name b.upper) = some (.int zu)) : zl ≤ zu := by
  have h1 := hd st (orderedEnds b) (pointFrame σ st v a) h ⟨v, coversUnder_models hc⟩
    (by rw [orderedEnds_reads]; exact hr)
  have h2 : evalRel σ.toRelSetting (pointFrame σ st v a) (.cmp .le (.name b.lower) (.name b.upper)) = some true := h1
  simpa [evalRel, hlo, hhi, Cmp.eval] using h2

/-! ## The endpoints of a formed header -/

theorem versionType_parts {st : State σ} {r : String} {ty : σ.Ty} (h : st.versionType r [] = some ty) :
    ∃ ver, st.rootVer r = some ver ∧ st.tyOf ver = some ty := by
  cases h1 : st.rootVer r with
  | none => simp [State.versionType, h1] at h
  | some ver =>
    cases h2 : st.node? ver with
    | none => simp [State.versionType, h1, h2] at h
    | some n =>
      obtain ⟨nm, k, t⟩ := n
      cases k with
      | val _ => simp [State.versionType, h1, h2] at h
      | ver v =>
        have h' : some t = some ty := by simpa [State.versionType, h1, h2, pathTy] using h
        exact ⟨ver, rfl, by rw [tyOf_of_node? h2]; exact h'⟩

/-- What `HeaderInfo.formedIn` gives of a counted binder: its endpoints'
roots `rl` and `ru` hold versions of one type `tl` that has a range, the root
of its next value holds that type in each next-header input, and an entry
version its root has belongs to a root the entering state has. -/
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
          obtain ⟨⟨r1, r2⟩, r3⟩ := e2
          have htt := hl.same_ty _ _ r2
          subst htt
          obtain ⟨vl, a1, a2⟩ := versionType_parts htl
          obtain ⟨vu, a3, a4⟩ := versionType_parts htu
          refine ⟨rl, ru, vl, vu, tl, ⟨hnl, hnu, a1, a3, a2, a4, r1, fun he => ?_, fun s hs => ?_, c4⟩⟩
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
              exact ⟨Option.isNone_iff_eq_none.1 r4.1, versionType_parts hv⟩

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
      | (simp only [targetAt_owned, Bool.not_false, not_true_eq_false] at *; done)

/-- An iteration keeps the content of an endpoint, whose root no step of the
loop writes and no summary gives. -/
theorem endpoint_kept {entering : State σ} {h : HeaderInfo} {prev a : ArrivalAt σ}
    (hk : UnwrittenKept σ entering h prev a) {r ver : String} {p : Place} {ty : σ.Ty} {w : Owned}
    (hf : entering.formal? r = none) (hv : entering.rootVer r = some ver) (ht : entering.tyOf ver = some ty)
    (hs : h.summaries.any (·.1 == r) = false) (hw : ∀ x ∈ h.writes, x.1 ≠ r) (hp : prev.place r = some p)
    (hg : prev.store.get? p = some (.owned w)) : a.store.get? p = some (.owned w) := by
  have hrep : h.replacesBinding r = false := by
    unfold HeaderInfo.replacesBinding
    rw [hs, Bool.or_false, List.any_eq_false]
    intro x hx hc
    rw [Bool.and_eq_true] at hc
    exact hw x hx (beq_iff_eq.1 hc.1)
  have hfil : h.writes.filter (·.1 == r) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx hc
    exact hw x hx (beq_iff_eq.1 hc)
  obtain ⟨_, _, _, hr⟩ := hk
  have h1 := hr (r, ver) (mem_of_lookup _ hv) p hp
  dsimp only at h1
  rw [hf] at h1
  dsimp only at h1
  rw [hg, ht, hfil, hrep] at h1
  cases hg' : a.store.get? p with
  | none =>
    rw [hg'] at h1
    dsimp only at h1
    rcases h1 with h1 | h1 <;> cases h1
  | some hd =>
    rw [hg'] at h1
    cases hd with
    | owned w' =>
      have h2 : w = w' := h1.1
      rw [h2]
    | _ =>
      dsimp only at h1
      rcases h1 with h1 | h1 <;> cases h1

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

theorem headerCounts {derives : State σ → Obligation → Bool} (hd : DerivesSound σ derives) {entering : State σ}
    {h : HeaderInfo} {nexts : List (State σ)} {b : Counted} (hc : h.counted = some b) {rl ru vl vu : String}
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
  | base a v hcov _ hb hsi hreads _ =>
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
    refine ends_ordered hd hcov ho (List.all_eq_true.2 fun t ht => ?_)
      (evalVal_point hcov ok.nameLower ok.verLower hpl (hcl.symm.trans hgl) ok.tyLower)
      (evalVal_point hcov ok.nameUpper ok.verUpper hpu (hcu.symm.trans hgu) ok.tyUpper)
    refine List.all_eq_true.1 hr t ?_
    rcases List.mem_cons.1 ht with ht | ht
    · rw [ht]
      exact name_mem_valueReads ml ok.nameLower ok.verLower
    · rw [List.mem_singleton.1 ht]
      exact name_mem_valueReads mu ok.nameUpper ok.verUpper
  | next previous prev a st u v _ hst hcov _ hun hb hnb _ _ _ ih =>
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
    have hplace := hun.1
    obtain ⟨p2, q2, hp2, hq2, heq⟩ := hb b hc
    have hq3 : a.place b.next = some q2 := by simpa using hq2
    have e6 : p = p2 := by
      rw [hplace] at hp2
      exact Option.some.inj (hp.symm.trans hp2)
    subst e6
    obtain ⟨hfn, ver, hvn, htn⟩ := ok.next st hst
    obtain ⟨p3, hp3, _, ht3⟩ := plain_agrees hcov hfn hvn
    have e7 : q2 = p3 := Option.some.inj (hq3.symm.trans hp3)
    subst e7
    refine ⟨sl', su', ⟨pl, pu, p, bl, sl, zl, bu, su, zu, bz, sz, z + 1, by rw [hplace]; exact hpl,
      by rw [hplace]; exact hpu, by rw [hplace]; exact hp,
      endpoint_kept hun fl ok.verLower ok.tyLower sl' nl hpl hgl,
      endpoint_kept hun fu ok.verUpper ok.tyUpper su' nu hpu hgu, hg1, by omega, fun _ => by omega,
      Or.inr ⟨ht3 _ _ (heq.symm.trans hg1) htn, nl⟩⟩⟩

/-! ## The roots of the header's versions and summaries -/

/-- What a node, a value and a new version of a root the loop writes or
summarizes keep of a state, the header's versions and summaries keep. -/
theorem headerSummaries_inv (P : State σ → Prop) {entering : State σ} {h : HeaderInfo}
    (hnode : ∀ st name k ty, P st → P (st.addNode name k ty))
    (hvalue : ∀ st name sv ty, P st → P (st.addValue name sv ty))
    (hroot : ∀ st r ver, r ∈ h.overlayRoots ∨ h.summaries.any (·.1 == r) = true → P st → P (st.setRoot r ver))
    (h0 : P entering) : P (headerSummaries entering h) := by
  have hnodes : ∀ (l : List String) (k : NodeKind) (ty : σ.Ty) (st : State σ), P st →
      P (l.foldl (fun s key => s.addNode key k ty) st) := fun l k ty st h1 =>
    foldl_inv P l (fun s key _ hs => hnode s key k ty hs) st h1
  have hbases : P (headerBases entering h) := by
    unfold headerBases
    dsimp only
    refine foldl_inv P _ ?_ _ (hnodes _ _ _ _ (foldl_inv P _ ?_ _ h0))
    · intro st x _ hst
      obtain ⟨r, ts⟩ := x
      try dsimp only
      generalize h.selectorNames entering r ts = q
      obtain ⟨positions, parents⟩ := q
      try dsimp only
      split
      · exact hnodes _ _ _ _ hst
      · exact hnodes _ _ _ _ (hnodes _ _ _ _ hst)
    · intro st r hr hst
      try dsimp only
      split
      · split
        · exact hroot _ _ _ (Or.inl hr) (hnode _ _ _ _ hst)
        · exact hst
      · exact hst
  unfold headerSummaries
  dsimp only
  refine foldl_inv P _ ?_ _ hbases
  intro st x hx hst
  obtain ⟨r, ts⟩ := x
  try dsimp only
  split
  · exact hroot _ _ _ (Or.inr (List.any_eq_true.2 ⟨(r, ts), hx, beq_self_eq_true r⟩))
      (hnode _ _ _ _ (hvalue _ _ _ _ (hnodes _ _ _ _ hst)))
  · exact hst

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

/-- A well-formed state's known referents are its formals, whatever names it
binds: none of them names one. -/
theorem formal?_eq {st : State σ} (w : WF st) (r : String) : st.formal? r = st.known.lookup r := by
  unfold State.formal?
  cases hk : st.known.lookup r with
  | none => split <;> rfl
  | some d =>
    have hm := mem_of_lookup _ hk
    have hu : st.names.any (·.2 == r) = false := (w.known _ hm).unnamed
    have he : st.known.isEmpty = false := by
      cases hs : st.known with
      | nil =>
        rw [hs] at hm
        cases hm
      | cons _ _ => rfl
    simp [he, hu]

theorem evalRel_le {f : RelFrame σ.toRelSetting} {s t : Term} {x y : Int}
    (hs : evalVal σ.toRelSetting f s = some (.int x)) (ht : evalVal σ.toRelSetting f t = some (.int y))
    (h : x ≤ y) : evalRel σ.toRelSetting f (.cmp .le s t) = some true := by
  simp [evalRel, hs, ht, Cmp.eval, h]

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
  have hfresh : ∀ n ∈ s.nodes, List.lookup n.name [(b.value, some (Held.owned (.int bz sz z)))] = none := by
    intro n hn
    have hne : n.name ≠ b.value := by
      intro he
      rw [← he, has_of_mem hn] at h1
      cases h1
    rw [List.lookup_cons, beq_eq_false_iff_ne.2 hne]
    rfl
  have hc' := coversUnder_supply _ hfresh hc
  have hev := evalAll_supply w s _ hfresh
  have hown : (w.supply [(b.value, some (Held.owned (.int bz sz z)))]).own b.value = some (.owned (.int bz sz z)) :=
    supply_own w (by simp)
  generalize w.supply [(b.value, some (Held.owned (.int bz sz z)))] = w' at hc' hev hown ⊢
  rw [← hev] at hcl hcu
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
    rw [formal?_eq (wellFormed_iff.1 hw') r, formal?_eq (wellFormed_iff.1 hw) r, hA.known]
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
  refine coversUnder_grow hw hw' hsub hA.joins (fun r hr => ?_) (fun f hf => ?_) hc'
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
        obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.1 (hentry hh0)
        obtain ⟨p', hp', hag⟩ := hc'.2.2.2.1 (b.root, v0) (mem_of_lookup _ hv0)
        unfold RootAgreement at hag
        dsimp only at hag hp'
        rw [hbroot] at hag
        have hpp : p = p' := Option.some.inj (hp.symm.trans hp')
        subst hpp
        obtain ⟨h4, h5⟩ := hag.2.2 hh0
        rw [content_cases w' hw hw' hsub (Or.inl hh0), tyOf_cases hw hw' hsub (Or.inl hh0)]
        exact ⟨h4, h5⟩
    · have hr' := (List.mem_filter.1 hr).1
      obtain ⟨p', hp', hag⟩ := hc'.2.2.2.1 r hr'
      exact ⟨p', hp', rootAgreement_formal w' hw hw' hsub hentryT (hformal r.1) hr' hag⟩
  · rcases hA.facts f hf with h2 | h2 | ⟨h2, h3⟩
    · exact Or.inl h2
    · exact Or.inr (typeFact_true hl hw' a nval rfl (by rw [cval]; rfl) h2)
    · have hs : f.source ≠ .type := by
        rw [h2]
        intro he
        cases he
      rcases h3 with h3 | ⟨ho, h3⟩
      · exact Or.inr (relFact_true h3 hs (evalRel_le hxl hx hlz))
      · exact Or.inr (relFact_true h3 hs (evalRel_le hx hxu (hzu ho)))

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
  obtain ⟨hl, hw, _, hf, ha⟩ := harr
  have w0 := wellFormed_iff.1 hw
  have ok := headerOk_of hf
  have ap := ok.apart
  have hm := headerSummaries_made hl w0 ok
  have hwH := hm.wf
  have hwv := (headerValues_wf hl derives w0 ok).2.wellFormed
  revert hwv
  unfold headerValues
  dsimp only
  cases hc : h.counted with
  | none => exact fun _ => ⟨w, hcov, keeps_refl⟩
  | some b =>
    dsimp only
    obtain ⟨rl, ru, vl, vu, tl, cok⟩ := countedOk_of hl hf hc
    obtain ⟨sl', su', pl, pu, p, bl, sl, zl, bu, su, zu, bz, sz, z, hpl, hpu, hp, hgl, hgu, hg, hlz, hzu, hty⟩ :=
      headerCounts hd hc cok ha
    have hends : ∀ x rt pt wt, entering.names.lookup x = some rt → a.place rt = some pt →
        a.store.get? pt = some (.owned wt) → ∀ rt' ver, (headerSummaries entering h).names.lookup x = some rt' →
        (headerSummaries entering h).rootVer rt' = some ver → ∃ ty hd,
          (headerSummaries entering h).tyOf ver = some ty ∧
          contentIn (evalAll σ w (headerSummaries entering h)) ver = some hd ∧ hd = .owned wt ∧
          typedHeld σ hd ty = true := by
      intro x rt pt wt hx hpt hgt rt' ver hx' hv
      have hrt : rt' = rt := by
        rw [hm.rooted.names, hx] at hx'
        exact (Option.some.inj hx').symm
      subst hrt
      obtain ⟨p1, hp1, hg1, ht1⟩ := plain_agrees hcov (formal?_of_name hx') hv
      have hpp : p1 = pt := Option.some.inj (hp1.symm.trans hpt)
      subst hpp
      have hcv := hg1.symm.trans hgt
      obtain ⟨ty, hty⟩ := tyOf_of_node (node_of_content hcv)
      exact ⟨ty, _, hty, hcv, rfl, ht1 _ _ hgt hty⟩
    have hR := valuesFor_reads hl hwH hcov [b.lower, b.upper] (by
      intro x hx rt ver h1 h2
      have h3 : ∃ ty hd, (headerSummaries entering h).tyOf ver = some ty ∧
          contentIn (evalAll σ w (headerSummaries entering h)) ver = some hd ∧ typedHeld σ hd ty = true := by
        rcases List.mem_cons.1 hx with hx | hx
        · subst hx
          obtain ⟨ty, hd, e1, e2, _, e3⟩ := hends _ _ _ _ cok.nameLower hpl hgl rt ver h1 h2
          exact ⟨ty, hd, e1, e2, e3⟩
        · have hx := List.mem_singleton.1 hx
          subst hx
          obtain ⟨ty, hd, e1, e2, _, e3⟩ := hends _ _ _ _ cok.nameUpper hpu hgu rt ver h1 h2
          exact ⟨ty, hd, e1, e2, e3⟩
      obtain ⟨ty, hd, e1, e2, e3⟩ := h3
      exact ⟨ty, hd, e1, e2, inTypeRange_of_typedHeld e3⟩)
    have hE := valuesFor_empty hl hwH [b.lower, b.upper]
    generalize (headerSummaries entering h).valuesFor [b.lower, b.upper] (fun _ => none) (some []) = R at hR hE ⊢
    obtain ⟨s, m⟩ := R
    have hsw : WF s := hR.wf
    have hkept : Kept (headerSummaries entering h) s := hR.kept
    have hsc : CoversUnder σ s a w := hR.covers
    dsimp only
    cases hlo : m.name b.lower with
    | none => cases m.name b.upper <;> exact fun _ => ⟨w, hsc, keeps_refl⟩
    | some lo =>
      cases hhi : m.name b.upper with
      | none => exact fun _ => ⟨w, hsc, keeps_refl⟩
      | some hi =>
        obtain ⟨r1, ver1, t1, sv1, d1, n1, v1, ty1, c1, m1, k1⟩ := hR.value _ _ hlo
        obtain ⟨r2, ver2, t2, sv2, d2, n2, v2, ty2, c2, m2, k2⟩ := hR.value _ _ hhi
        have htlo : s.tyOf lo = some t1 := tyOf_of_mem hsw.nodup m1
        dsimp only
        rw [htlo]
        dsimp only
        intro hwT
        have hr1 : r1 = rl := by
          rw [hm.rooted.names, cok.nameLower] at n1
          exact (Option.some.inj n1).symm
        have hd1 : d1 = .owned (.int bl sl zl) ∧ typedHeld σ d1 t1 = true := by
          obtain ⟨ty, hd, e1, e2, e3, e4⟩ := hends _ _ _ _ cok.nameLower hpl hgl r1 ver1 n1 v1
          rw [ty1] at e1
          rw [c1] at e2
          rw [Option.some.inj e1, Option.some.inj e2]
          exact ⟨e3, e4⟩
        have hd2 : d2 = .owned (.int bu su zu) := by
          obtain ⟨ty, hd, _, e2, e3, _⟩ := hends _ _ _ _ cok.nameUpper hpu hgu r2 ver2 n2 v2
          rw [c2] at e2
          rw [Option.some.inj e2]
          exact e3
        rw [hd1.1] at k1
        rw [hd2] at k2
        have htz : typedHeld σ (.owned (.int bz sz z)) t1 = true := by
          rcases hty with he | ⟨he, hnw⟩
          · rw [hg, hgl] at he
            rw [Option.some.inj he, ← hd1.1]
            exact hd1.2
          · rw [hr1, headerSummaries_rootVer sl' hnw, cok.verLower] at v1
            rw [← Option.some.inj v1, hm.rooted.adds.kept.tyOf _ cok.tyLower] at ty1
            rw [← Option.some.inj ty1]
            exact he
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
        have hne : b.ver ≠ b.value := by
          have hn := ap.binders
          rw [hbn, List.nodup_cons] at hn
          exact fun he => hn.1 (by rw [he]; exact List.mem_cons_self)
        have f1 := ok.freshBinder mv
        have f2 := ok.freshBinder mr
        have hv0 := hm.unused f1 (ap.binder _ mv).1 (ap.binder _ mv).2
        have u1 : Unused s b.value := hE.unused _ (fresh_parts f1).2.2.1 hv0
        have u2 : Unused s b.ver := hE.unused _ (fresh_parts f2).2.2.1
          (hm.unused f2 (ap.binder _ mr).1 (ap.binder _ mr).2)
        obtain ⟨terms, hA⟩ := binderValue_added (b := b) (ty := t1) u1.new (u2.addValue hne .own t1).new
        have hB := binderFacts_added hA (h.name ++ " binder lower") (h.name ++ " binder upper") lo hi
          (derives entering (orderedEnds b))
        refine ⟨w.supply [(b.value, some (.owned (.int bz sz z)))], ?_,
          keeps_supply _ (fresh_parts f1).1 hv0.new⟩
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
