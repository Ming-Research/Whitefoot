module

public import Whitefoot.StateProof.Basics
public import Whitefoot.StateProof.Call
public import Whitefoot.StateProof.Values
public import Whitefoot.StateProof.Selections
public import Whitefoot.StateProof.Extend.Base
public import Whitefoot.CoverCheck

/-!
# Piece 2a of part L8's proofs: the store frame and the acts of an edge (#895)

`storeChangeKeepsCovered` proves `StoreChangeKeepsCovered`: a change of the
store that keeps what a state's roots read keeps the arrival covered, but
for the roots left out. `edgeActsCovered_of` proves `EdgeActsCovered` from
`TransfersExtend` and `ValuesForCovered`: a binding's coming to exist, a
branch's edge, a selection's arm, a counted binder's edge, the entry of an
atomic statement's block and a root's leaving scope.
`research/investigations/spec-redesign/LEAN-L8.md`, "The pieces of the
proofs", says what each piece proves and what it may take.

- `readsKept_put` gives the frame's premise (`ReadsKept`) of one put at a
  place apart from what the other roots read (`PlaceApart`), the written
  root left out. It follows an observation down its path: a put that is not
  at or above a place of the path keeps the tag and the number of parts
  there, and a put apart from the descriptors keeps the layout, so the path
  meets the same places before and after it (`observe_put`).
- `readsKept_fresh` and `readsKept_storeRoot` give it of a put at a new
  root's place and of a change under one store root no root reads.
- `evalAll_place_fresh`: a root no node of a state names can be given a
  place without changing any node's content.
- `covers_placed` takes the coverage of a state to one with a new root, whose
  further facts hold.
-/

@[expose] public section


namespace Kernel
namespace StateProof

open Growing (val_content fresh_parts wf_canon canon_of_has contentValue_some FactTrue rootAgreement_grow coversUnder_grow)
open ValueActs (fresh_ne_entry evalVal_termOf)
open Extend (foldl_inv addNode_known addNode_names)

variable {σ : StateSetting}

/-! ## The frame of a store change -/

/-- With no root left out, `CoversExcept` is `CoversUnder`. -/
theorem coversExcept_none {st : State σ} {a : ArrivalAt σ} {v : SValuation}
    (h : CoversExcept σ st a v (fun _ => false)) : CoversUnder σ st a v :=
  ⟨h.1, h.2.1, h.2.2.1, fun r hr => h.2.2.2.1 r hr rfl, h.2.2.2.2⟩

/-- A formal referent's agreement reads the current store only through its
observations, and through what `ReadsKept` compares beside them. -/
theorem formalAgreement_store {st : State σ} {d : FormalReads} {memo : List (String × Option Held)}
    {entry now now' : Store} {root ver : String} {p : Place}
    (hk : ∀ h ty, contentIn memo d.capture = some h → st.tyOf (entryVerName root) = some ty →
      observedEach st d memo entry ty (captureContents now' h) =
        observedEach st d memo entry ty (captureContents now h) ∧
      ordinaryParents (captureContents now' h) (observedEach st d memo entry ty (captureContents now h)) =
        ordinaryParents (captureContents now h) (observedEach st d memo entry ty (captureContents now h)) ∧
      ((∀ b es ks, h ≠ .range b es ks) → observedEach st d memo entry ty (captureContents now h) ≠ [] →
        (captureContents now' h).isSome = (captureContents now h).isSome ∧
        ∀ t : σ.Ty, (captureContents now' h).all (fun w => inTypeRange σ (.owned w) t) =
          (captureContents now h).all (fun w => inTypeRange σ (.owned w) t)))
    (h : formalAgreement st d memo entry now root ver p = true) :
    formalAgreement st d memo entry now' root ver p = true := by
  unfold formalAgreement at h ⊢
  cases hc : contentIn memo d.capture with
  | none => simp [hc] at h
  | some c =>
    cases ht : st.tyOf (entryVerName root) with
    | none => simp [hc, ht] at h
    | some ty =>
      cases hu : st.tyOf ver with
      | none => simp [hc, ht, hu] at h
      | some cur =>
        simp only [hc, ht, hu] at h ⊢
        obtain ⟨hobs, parents, hshape⟩ := hk c ty hc ht
        unfold ordinaryAgreement at h ⊢
        rw [hobs, parents]
        by_cases hne : observedEach st d memo entry ty (captureContents now c) = []
        · rw [hne] at h ⊢
          cases c <;> exact h
        · cases c
          case range => exact h
          all_goals
            obtain ⟨h1, h2⟩ := hshape (fun _ _ _ h => nomatch h) hne
            dsimp only at h ⊢
            rw [h1, h2 cur]
            exact h

/-- A root's agreement with the stores reads the current store only where
`ReadsKept` compares it. -/
theorem rootAgreement_store {st : State σ} {memo : List (String × Option Held)} {entry now now' : Store}
    {root ver : String} {p : Place}
    (hk : match st.formal? root with
      | none => now'.get? p = now.get? p
      | some d => ∀ h ty, contentIn memo d.capture = some h → st.tyOf (entryVerName root) = some ty →
          observedEach st d memo entry ty (captureContents now' h) =
            observedEach st d memo entry ty (captureContents now h) ∧
          ordinaryParents (captureContents now' h) (observedEach st d memo entry ty (captureContents now h)) =
            ordinaryParents (captureContents now h) (observedEach st d memo entry ty (captureContents now h)) ∧
          ((∀ b es ks, h ≠ .range b es ks) → observedEach st d memo entry ty (captureContents now h) ≠ [] →
            (captureContents now' h).isSome = (captureContents now h).isSome ∧
            ∀ t : σ.Ty, (captureContents now' h).all (fun w => inTypeRange σ (.owned w) t) =
              (captureContents now h).all (fun w => inTypeRange σ (.owned w) t)))
    (h : RootAgreement st memo entry now root ver p) : RootAgreement st memo entry now' root ver p := by
  unfold RootAgreement at h ⊢
  cases hf : st.formal? root with
  | none =>
    simp only [hf] at hk h ⊢
    rw [hk]
    exact h
  | some d =>
    simp only [hf] at hk h ⊢
    exact formalAgreement_store hk h

theorem storeChange : StoreChangeKeepsCovered := by
  intro σ st a a' v v' except hw hc htook hplace hcont hentry hatook hroots hconst hreads
  obtain ⟨ht, _, hch, hr, hf⟩ := hc
  have hh : ∀ c, v'.holds c = v.holds c := fun c => by
    unfold SValuation.holds
    rw [htook]
  refine ⟨htook.trans (ht.trans hatook.symm), hplace, ?_, ?_, ?_⟩
  · intro e he hc
    rw [hh] at hc
    rw [htook]
    exact hch e he hc
  · intro r hrm hex
    obtain ⟨p, hpl, hag⟩ := hr r hrm
    refine ⟨p, (hroots r hrm).trans hpl, ?_⟩
    rw [hcont, hentry]
    exact rootAgreement_store (hreads r hrm hex p hpl) hag
  · rw [hentry]
    exact factsHold_of_agreement hw (fun n _ => by rw [hcont]) (fun fact _ h => (hh fact.cond).symm.trans h)
      (fun _ _ _ _ => rfl) hconst hf

/-! ## Places -/

theorem covers_iff {p q : Place} : p.covers q = true ↔ q.root = p.root ∧ p.path <+: q.path := by
  simp [Place.covers, List.isPrefixOf_iff_prefix]

theorem covers_self (p : Place) : p.covers p = true := covers_iff.2 ⟨rfl, List.prefix_refl _⟩

theorem overlaps_comm (p q : Place) : p.overlaps q = q.overlaps p := by
  unfold Place.overlaps
  exact Bool.or_comm _ _

/-- A place apart from another is apart from every place under it. -/
theorem apart_of_covers {p q z : Place} (ha : q.overlaps p = false) (hz : q.covers z = true) :
    p.overlaps z = false := by
  cases ho : p.overlaps z with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨hr, hp⟩ := covers_iff.1 hz
    have h : q.overlaps p = true := by
      unfold Place.overlaps at ho ⊢
      rw [Bool.or_eq_true] at ho ⊢
      rcases ho with ho | ho
      · obtain ⟨hr', hp'⟩ := covers_iff.1 ho
        rcases List.prefix_or_prefix_of_prefix hp hp' with h | h
        · exact Or.inl (covers_iff.2 ⟨hr'.symm.trans hr, h⟩)
        · exact Or.inr (covers_iff.2 ⟨hr.symm.trans hr', h⟩)
      · obtain ⟨hr', hp'⟩ := covers_iff.1 ho
        exact Or.inl (covers_iff.2 ⟨hr'.trans hr, hp.trans hp'⟩)
    rw [ha] at h
    cases h

/-! ## A change apart from every root's place -/

/-- What an agreeing formal referent's capture is: typed contents under the
root's place. -/
theorem formalAgreement_capture {st : State σ} {d : FormalReads} {memo : List (String × Option Held)}
    {entry now : Store} {root ver : String} {p : Place}
    (h : formalAgreement st d memo entry now root ver p = true) {c : Held} {ty : σ.Ty}
    (hc : contentIn memo d.capture = some c) (ht : st.tyOf (entryVerName root) = some ty) :
    captureTyped σ ty d.mode entry p c = true ∧
      sameHeld (some c) (contentIn memo (entryVerName d.parameter)) = true ∧
      ∃ cur, st.tyOf ver = some cur ∧ σ.sameTy ty cur = true := by
  unfold formalAgreement at h
  cases hu : st.tyOf ver with
  | none => simp [hc, ht, hu] at h
  | some cur =>
    simp only [hc, ht, hu, Bool.and_eq_true] at h
    exact ⟨h.1.1.1.1.2, h.1.1.1.1.1.2, cur, rfl, h.1.1.1.1.1.1.2⟩

/-- A capture's contents are read under the place it is captured at. -/
theorem captureContents_same {s t entry : Store} {ty : σ.Ty} {mode : Option RangeMode} {p : Place} {c : Held}
    (hz : ∀ z, p.covers z = true → t.get? z = s.get? z) (ht : captureTyped σ ty mode entry p c = true) :
    captureContents t c = captureContents s c := by
  cases c with
  | owned w => rfl
  | ref q =>
    simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at ht
    have hq : p = q := ht.1.2
    subst hq
    simp only [captureContents, ownedAt, hz p (covers_self p)]
  | range b es =>
    simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at ht
    have hb : p = b := ht.1.1.1.2
    subst hb
    have hall : ∀ q ∈ es, b.covers q = true := by
      have hel := ht.2
      cases he : σ.element ty with
      | none =>
        rw [he] at hel
        cases hel
      | some el =>
        rw [he] at hel
        intro q hq
        have h := List.all_eq_true.1 (show es.all (fun q => b.covers q &&
          (ownedAt entry q).any (fun w => typedHeld σ (.owned w) el)) = true from hel) q hq
        exact (Bool.and_eq_true_iff.1 h).1
    have hm : es.map (ownedAt t) = es.map (ownedAt s) :=
      List.map_congr_left fun q hq => by simp only [ownedAt, hz q (hall q hq)]
    simp only [captureContents, projectRange, projectSlots, hm]

/-- A store that keeps each place under each root's place keeps what the
state reads. -/
theorem readsKept_off {st : State σ} {a a' : ArrivalAt σ} {v : SValuation} (hc : CoversUnder σ st a v)
    (except : String → Bool)
    (hk : ∀ r ∈ st.roots, ∀ q, a.place r.1 = some q → ∀ z, q.covers z = true →
      a'.store.get? z = a.store.get? z) : ReadsKept st (evalAll σ v st) a a' except := by
  intro r hr _ p hp
  have hz := hk r hr p hp
  obtain ⟨p', hp', hag⟩ := hc.2.2.2.1 r hr
  rw [hp] at hp'
  cases hp'
  unfold RootAgreement at hag
  cases hf : st.formal? r.1 with
  | none => exact hz p (covers_self p)
  | some d =>
    simp only [hf] at hag
    intro h ty hcap hty
    rw [captureContents_same hz (formalAgreement_capture hag hcap hty).1]
    exact ⟨rfl, rfl, fun _ _ => ⟨rfl, fun _ => rfl⟩⟩

/-- A put at a new root's place, apart from every root's, keeps what the
state reads. -/
theorem readsKept_fresh {st : State σ} {a a' : ArrivalAt σ} {v : SValuation} {p : Place} {h : Option Held}
    (hc : CoversUnder σ st a v) (hf : FreshPlacement st a p) (hw : a.store.put p h = some a'.store)
    (except : String → Bool) : ReadsKept st (evalAll σ v st) a a' except :=
  readsKept_off hc except fun r hr q hq _ hz => get?_put_apart hw (apart_of_covers (hf r hr q hq) hz)

/-- A change under one store root that no root of the state reads under
keeps what the state reads. -/
theorem readsKept_storeRoot {st : State σ} {a a' : ArrivalAt σ} {v : SValuation} {r : Root}
    (hc : CoversUnder σ st a v) (hf : StoreRootApart st a r)
    (hk : ∀ q : Place, q.root ≠ r → a'.store.get? q = a.store.get? q)
    (except : String → Bool) : ReadsKept st (evalAll σ v st) a a' except := by
  refine readsKept_off hc except fun x hx q hq z hz => hk z ?_
  have h := List.all_eq_true.1 (show st.roots.all _ = true from hf) x hx
  have hq' := (Bool.and_eq_true_iff.1 h).1
  rw [hq] at hq'
  have hne : (q.root != r) = true := hq'
  rw [(covers_iff.1 hz).1]
  simpa using hne

/-- A store that holds at one root what it held there, and elsewhere too, keeps what
the state reads. -/
theorem readsKept_root {st : State σ} {a a' : ArrivalAt σ} {v : SValuation} {r : Root}
    (hc : CoversUnder σ st a v) (still : a'.store.root? r = a.store.root? r)
    (hk : ∀ q : Place, q.root ≠ r → a'.store.get? q = a.store.get? q)
    (except : String → Bool) : ReadsKept st (evalAll σ v st) a a' except := by
  refine readsKept_off hc except fun _ _ _ _ z _ => ?_
  by_cases same : z.root = r
  · unfold Store.get?
    rw [same, still]
  · exact hk z same

/-! ## A put and the shape above it -/

/-- A put that is not at or above a place keeps whether the place holds an
owned value, the value's tag and its number of parts, and a value it changes
is of a variant. -/
theorem shape_put {s t : Store} {p z : Place} {h : Option Held} (hw : s.put p h = some t)
    (hc : p.covers z = false) :
    ownedAt t z = ownedAt s z ∨ ∃ a b, ownedAt s z = some a ∧ ownedAt t z = some b ∧
      a.tag? = b.tag? ∧ a.partCount = b.partCount ∧ SameVariant a b := by
  cases ho : p.overlaps z with
  | false => exact Or.inl (by simp only [ownedAt, get?_put_apart hw ho])
  | true =>
    right
    have hz : z.covers p = true := by
      unfold Place.overlaps at ho
      rw [hc, Bool.false_or] at ho
      exact ho
    obtain ⟨hr, tail, ht⟩ := covers_iff.1 hz
    obtain ⟨pr, pp⟩ := p
    obtain ⟨zr, zp⟩ := z
    change pr = zr at hr
    change zp ++ tail = pp at ht
    subst hr
    subst ht
    cases tail with
    | nil =>
      exfalso
      have hcov : (Place.mk pr (zp ++ [])).covers ⟨pr, zp⟩ = true := covers_iff.2 ⟨rfl, by simp⟩
      rw [hc] at hcov
      cases hcov
    | cons i rest =>
      cases zp with
      | nil =>
        obtain ⟨x, u, u', _, hroot, hx, rfl⟩ := put_part (show s.put ⟨pr, i :: rest⟩ h = some t from hw)
        exact ⟨u, u', by simp only [ownedAt, Store.get?, hroot],
          by simp only [ownedAt, Store.get?, Store.root?_setRoot_self], (setAt_shape hx).1, (setAt_shape hx).2,
          setAt_tag hx⟩
      | cons k zp =>
        obtain ⟨x, u, u', _, hroot, hx, rfl⟩ :=
          put_part (show s.put ⟨pr, k :: (zp ++ i :: rest)⟩ h = some t from hw)
        obtain ⟨a, b, h1, h2, h3⟩ := setAt_above (k :: zp) i rest u u' x hx
        exact ⟨a, b, by simp only [ownedAt, Store.get?, hroot, h1, Option.map_some],
          by simp only [ownedAt, Store.get?, Store.root?_setRoot_self, h2, Option.map_some], (setAt_shape h3).1,
          (setAt_shape h3).2, setAt_tag h3⟩

theorem shape_put_none {s t : Store} {p z : Place} {h : Option Held} (hw : s.put p h = some t)
    (hc : p.covers z = false) (hs : ownedAt s z = none) : ownedAt t z = none := by
  rcases shape_put hw hc with he | ⟨a, _, ha, _⟩
  · rw [he, hs]
  · rw [hs] at ha
    cases ha

theorem shape_put_some {s t : Store} {p z : Place} {h : Option Held} (hw : s.put p h = some t)
    (hc : p.covers z = false) {a : Owned} (hs : ownedAt s z = some a) :
    ∃ b, ownedAt t z = some b ∧ a.tag? = b.tag? ∧ a.partCount = b.partCount := by
  rcases shape_put hw hc with he | ⟨a', b, ha, hb, h1, h2, _⟩
  · exact ⟨a, he.trans hs, rfl, rfl⟩
  · rw [hs] at ha
    cases ha
    exact ⟨b, hb, h1, h2⟩

/-- A put that is not at or above a place keeps the types whose range the
place's content lies in. -/
theorem inRange_put {s t : Store} {p z : Place} {h : Option Held} (hw : s.put p h = some t)
    (hc : p.covers z = false) (ty : σ.Ty) : (ownedAt t z).isSome = (ownedAt s z).isSome ∧
      (ownedAt t z).all (fun w => inTypeRange σ (.owned w) ty) =
        (ownedAt s z).all (fun w => inTypeRange σ (.owned w) ty) := by
  rcases shape_put hw hc with he | ⟨a, b, ha, hb, _, _, h1⟩
  · rw [he]
    exact ⟨rfl, rfl⟩
  · rw [ha, hb]
    exact ⟨rfl, (inRange_tag ty h1).symm⟩

/-- An observation of a content that is no range's has a part, whatever its
path meets. -/
theorem observePath_ne (idx : String → Option Int) {projected : Bool} (hp : projected = false) :
    ∀ (obs : ObservationPath) (path : Path) (ty : σ.Ty) (w : Option Owned),
      observePath σ idx obs path ty w projected ≠ [] := by
  subst hp
  intro obs
  induction obs with
  | nil =>
    intro path ty w
    simp [observePath]
  | cons step rest ih =>
    intro path ty w
    cases step with
    | missing => simp only [observePath] <;> exact List.cons_ne_nil _ _
    | field f =>
      simp only [observePath] <;> repeat' split
      all_goals first
        | exact ih _ _ _
        | exact List.cons_ne_nil _ _
    | payload vn f =>
      simp only [observePath] <;> repeat' split
      all_goals exact List.cons_ne_nil _ _
    | measure m =>
      simp only [observePath, Bool.false_eq_true, ↓reduceIte] <;>
        exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    | index z =>
      simp only [observePath] <;> split
      · refine List.append_ne_nil_of_right_ne_nil _ ?_
        split <;> exact List.cons_ne_nil _ _
      · exact List.cons_ne_nil _ _
    | every =>
      simp only [observePath] <;> exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    | group sel =>
      simp only [observePath] <;> refine List.append_ne_nil_of_right_ne_nil _ ?_
      split <;> exact List.cons_ne_nil _ _

theorem ownedAt_put {s t : Store} {p z : Place} {h : Option Held} (hw : s.put p h = some t)
    (ho : p.overlaps z = false) : ownedAt t z = ownedAt s z := by
  simp only [ownedAt, get?_put_apart hw ho]

/-! ## The parts of an observation

The steps of an observation's path are `Selections.lean`'s (`step_field` to
`step_group`), whose parts name the layout they read (`layoutWords`), so the
induction of `observe_put` compares the parts of two stores part by part. -/

section Steps

variable (idx : String → Option Int) (rest : ObservationPath) (vp : Path) (ty : σ.Ty)

/-- An observation of a place with no value lists the place itself. -/
theorem observe_none (step : ObservationStep) :
    ∃ part ∈ observePath σ idx (step :: rest) vp ty none false, part.lookup = none ∧ part.path = vp := by
  cases step with
  | missing => simp [observePath]
  | field f =>
    cases hf : σ.field ty f with
    | none =>
      rw [step_field_none idx f rest vp ty none false hf]
      simp [absentPart]
    | some e =>
      rw [step_field idx f rest vp ty e.2 e.1 none false hf]
      simp [absentPart]
  | payload vn f =>
    simp only [observePath, Option.bind_none, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    split <;> simp
  | measure m => simp [observePath]
  | index z => simp [observePath]
  | every => simp [observePath]
  | group sel => cases sel <;> simp [observePath]

end Steps

/-- An observation from a place lists a part at or below the place that is no
length an element is looked up by. -/
theorem observe_head (idx : String → Option Int) : ∀ (obs : ObservationPath) (vp : Path) (ty : σ.Ty) (w : Option Owned),
    ∃ part ∈ observePath σ idx obs vp ty w false, part.lookup = none ∧ ∃ s, part.path = vp ++ s
  | [], vp, ty, w => by
    rw [observe_nil]
    exact ⟨_, List.mem_cons_self, rfl, [], (List.append_nil vp).symm⟩
  | step :: rest, vp, ty, none => by
    obtain ⟨part, hm, hl, hp⟩ := observe_none idx rest vp ty step
    exact ⟨part, hm, hl, [], by rw [hp, List.append_nil]⟩
  | step :: rest, vp, ty, some a => by
    have here : ∀ {l : List ObservedPart} {part : ObservedPart}, part ∈ l → part.lookup = none ∧ part.path = vp →
        ∃ part ∈ l, part.lookup = none ∧ ∃ s, part.path = vp ++ s :=
      fun hm hp => ⟨_, hm, hp.1, [], by rw [hp.2, List.append_nil]⟩
    have at_ : ∀ z, ∃ part ∈ observePath σ idx (.index z :: rest) vp ty (some a) false,
        part.lookup = none ∧ ∃ s, part.path = vp ++ s := by
      intro z
      cases he : σ.element ty with
      | none =>
        rw [step_index_none idx z rest vp ty (some a) false he]
        exact here List.mem_cons_self ⟨rfl, rfl⟩
      | some el =>
        rw [step_index idx z rest vp ty el (some a) false he]
        cases slotOf σ false ty (some a) z with
        | none => exact here (List.mem_append_right _ List.mem_cons_self) ⟨rfl, rfl⟩
        | some k => exact here (List.mem_append_right _ List.mem_cons_self) ⟨rfl, rfl⟩
    cases step with
    | missing => exact here (part := { path := vp, support := true, typed := false }) (by simp [observePath]) ⟨rfl, rfl⟩
    | field f =>
      cases hf : σ.field ty f with
      | none =>
        rw [step_field_none idx f rest vp ty (some a) false hf]
        exact here List.mem_cons_self ⟨rfl, rfl⟩
      | some e =>
        obtain ⟨i, el⟩ := e
        rw [step_field idx f rest vp ty el i (some a) false hf]
        obtain ⟨part, hm, hl, s, hs⟩ := observe_head idx rest (vp ++ [i]) el (a.at? [i])
        exact ⟨part, hm, hl, [i] ++ s, by rw [hs, List.append_assoc]⟩
    | payload vn f =>
      rw [step_payload]
      exact here List.mem_cons_self ⟨rfl, rfl⟩
    | measure m =>
      rw [step_measure]
      exact ⟨_, List.mem_append_right _ List.mem_cons_self, rfl, _, rfl⟩
    | index z => exact at_ z
    | every =>
      rw [step_every]
      exact here (List.mem_append_right _ List.mem_cons_self) ⟨rfl, rfl⟩
    | group sel =>
      rw [step_group]
      cases positionsOf σ idx false ty (some a) sel with
      | none => exact here (List.mem_append_right _ List.mem_cons_self) ⟨rfl, rfl⟩
      | some offs => exact here (List.mem_append_right _ List.mem_cons_self) ⟨rfl, rfl⟩

/-! ## An observation across a put -/

/-- A put at `p` leaves an observed part at `z` as it was: it is not at or
above a part that only supports the path, and it is apart from any other. -/
def PartApart (p z : Place) (part : ObservedPart) : Prop :=
  if part.prefixOnly then p.covers z = false else p.overlaps z = false

theorem partApart_covers {p z : Place} {part : ObservedPart} (h : PartApart p z part) : p.covers z = false := by
  unfold PartApart at h
  split at h
  · exact h
  · unfold Place.overlaps at h
    exact (Bool.or_eq_false_iff.1 h).1

theorem ordinaryParents_paths (a : Option Owned) (regions : List (List ObservedPart)) :
    ordinaryParents a regions = (regions.all fun ps => ps.all fun part =>
      (List.range part.path.length).all fun i => ordinaryNode (a.bind (·.at? (part.path.take i)))) := by
  cases a with
  | none => simp [ordinaryParents, ordinaryNode, List.all_eq_true]
  | some w =>
    rw [ordinaryParents, Option.all_some]
    refine listAll_congr _ fun ps _ => listAll_congr _ fun part _ => ?_
    unfold Owned.unmapped
    refine listAll_congr _ fun i _ => ?_
    simp only [Option.bind_some]
    cases w.at? (part.path.take i) with
    | none => rfl
    | some x => cases x <;> rfl

/-- A projected path starts in the logical sequence. Only its suffix
has parents in the store of the captured element. -/
theorem ordinaryParents_store {s t : Store} {c : Held} {regions : List (List ObservedPart)}
    (same : ∀ ps ∈ regions, ∀ part ∈ ps, ∀ z, physicalObservation c part = some z →
      ∀ q : Place, q.covers z = true → q ≠ z →
        ordinaryNode (ownedAt t q) = ordinaryNode (ownedAt s q)) :
    ordinaryParents (captureContents t c) regions = ordinaryParents (captureContents s c) regions := by
  rw [ordinaryParents_paths, ordinaryParents_paths]
  refine listAll_congr _ fun ps hp => listAll_congr _ fun part hm => listAll_congr _ fun i hi => ?_
  have atPrefix : ∀ (p : Place) (r : Path) (j : Nat), j < r.length →
      physicalObservation c part = some ⟨p.root, p.path ++ r⟩ →
      ordinaryNode (ownedAt t ⟨p.root, p.path ++ r.take j⟩) =
        ordinaryNode (ownedAt s ⟨p.root, p.path ++ r.take j⟩) := by
    intro p r j lt phys
    refine same ps hp part hm _ phys _ (covers_iff.2 ⟨rfl, r.drop j, ?_⟩) ?_
    · simp only [List.append_assoc, List.take_append_drop]
    · intro eq
      have len := congrArg (fun z : Place => z.path.length) eq
      simp only [List.length_append, List.length_take] at len
      omega
  have lt := List.mem_range.1 hi
  cases c with
  | owned _ => rfl
  | ref p ks =>
    have eq := atPrefix p part.path i lt rfl
    rw [ownedAt_suffix, ownedAt_suffix] at eq
    exact eq
  | range b es ks =>
    cases path : part.path with
    | nil => rw [path] at lt; cases lt
    | cons k r =>
      cases i with
      | zero => rfl
      | succ j =>
        change ordinaryNode ((projectRange t es).at? (k :: r.take j)) =
          ordinaryNode ((projectRange s es).at? (k :: r.take j))
        rw [projectRange_at, projectRange_at]
        cases hk : es[k]? with
        | none => rfl
        | some p =>
          rw [path, List.length_cons] at lt
          exact atPrefix p r j (Nat.lt_of_succ_lt_succ lt) (by simp [physicalObservation, path, hk])

theorem ordinaryParents_put {s t : Store} {p : Place} {h : Option Held} (hw : s.put p h = some t)
    {c : Held} {regions : List (List ObservedPart)}
    (apart : ∀ ps ∈ regions, ∀ part ∈ ps, ∀ z, physicalObservation c part = some z → PartApart p z part) :
    ordinaryParents (captureContents t c) regions = ordinaryParents (captureContents s c) regions := by
  refine ordinaryParents_store fun ps hp part hm z hz q cov _ => ?_
  have off : p.covers q = false := by
    cases hq : p.covers q with
    | false => rfl
    | true =>
      obtain ⟨r, a⟩ := covers_iff.1 hq
      obtain ⟨r', b⟩ := covers_iff.1 cov
      have bad := partApart_covers (apart ps hp part hm z hz)
      have yes : p.covers z = true := covers_iff.2 ⟨r'.trans r, a.trans b⟩
      rw [yes] at bad
      cases bad
  rcases shape_put hw off with eq | ⟨a, b, ha, hb, _, _, variants⟩
  · rw [eq]
  rw [ha, hb]
  rcases variants with ⟨tag, ta, tb⟩ | ⟨m, n, rfl, rfl⟩
  · have plain : ∀ x : Owned, x.tag? = some tag → ordinaryNode (some x) = true := by
      intro x hx
      cases x <;> first | rfl | cases hx
    rw [plain a ta, plain b tb]
  · rfl

theorem partApart_overlaps {p z : Place} {part : ObservedPart} (h : PartApart p z part)
    (hp : part.prefixOnly = false) : p.overlaps z = false := by
  unfold PartApart at h
  rw [hp] at h
  exact h

/-- Each part of an observation that starts at the path `vp` of a version,
held at the place `z`, is as a put at `p` leaves it. -/
def PartsApart (p : Place) (vp : Path) (z : Place) (parts : List ObservedPart) : Prop :=
  ∀ part ∈ parts, ∀ s, part.path = vp ++ s → PartApart p ⟨z.root, z.path ++ s⟩ part

theorem partsApart_mono {p : Place} {vp : Path} {z : Place} {l l' : List ObservedPart}
    (h : PartsApart p vp z l') (hs : ∀ x ∈ l, x ∈ l') : PartsApart p vp z l :=
  fun part hm => h part (hs part hm)

theorem partsApart_under {p : Place} {vp : Path} {z : Place} {l : List ObservedPart} (q : Path)
    (h : PartsApart p vp z l) : PartsApart p (vp ++ q) ⟨z.root, z.path ++ q⟩ l := by
  intro part hm s hp
  have h' := h part hm (q ++ s) (by rw [hp, List.append_assoc])
  rw [← List.append_assoc] at h'
  exact h'

theorem covers_of_partsApart {p : Place} {vp : Path} {z : Place} {l : List ObservedPart}
    (h : PartsApart p vp z l) (hl : ∃ part ∈ l, ∃ s, part.path = vp ++ s) : p.covers z = false := by
  obtain ⟨part, hm, s, hs⟩ := hl
  have h' := partApart_covers (h part hm s hs)
  cases hc : p.covers z with
  | false => rfl
  | true =>
    obtain ⟨hr, hp⟩ := covers_iff.1 hc
    have : p.covers ⟨z.root, z.path ++ s⟩ = true := covers_iff.2 ⟨hr, hp.trans (List.prefix_append _ _)⟩
    rw [h'] at this
    cases this

/-- A put apart from the descriptors of a layout lookup keeps the lookup and
the descriptors. -/
theorem deps_put (laws : StateLaws σ) {s t : Store} {p z : Place} {h : Option Held} (hw : s.put p h = some t)
    {a b : Owned} (hs : ownedAt s z = some a) (ht : ownedAt t z = some b) (tag : a.tag? = b.tag?)
    (size : a.partCount = b.partCount) {ty : σ.Ty} {vp : Path} (q : LayoutQuery)
    (hd : PartsApart p vp z (layoutWords σ false vp ty (some a) q)) :
    SameLayout σ ty a b q ∧
      layoutWords σ false vp ty (some b) q = layoutWords σ false vp ty (some a) q := by
  have words : ∀ c, layoutWords σ false vp ty (some c) q = (layoutPaths σ ty c q).map fun r =>
      ({ path := vp ++ r, value := listedValue σ ty c q r, support := true, descriptor := true,
         lookup := lookupOf σ ty c q r } : ObservedPart) :=
    fun _ => rfl
  rw [words] at hd
  have ho : ∀ r ∈ layoutPaths σ ty a q, p.overlaps ⟨z.root, z.path ++ r⟩ = false := by
    intro r hr
    exact partApart_overlaps (hd _ (List.mem_map.2 ⟨r, hr, rfl⟩) r rfl) rfl
  have hl := layout_put laws ty q hw hs ht tag size ho
  refine ⟨hl, ?_⟩
  rw [words, words, ← hl.1]
  apply List.map_congr_left
  intro r hr
  have he := ownedAt_put hw (ho r hr)
  rw [ownedAt_suffix t z r, ownedAt_suffix s z r, hs, ht] at he
  have he' : b.at? r = a.at? r := he
  rw [listedValue_same laws ty b a q r he', lookupOf_same laws ty b a q r he']

/-- An observation gives the same parts before and after a put that leaves
each of its parts as it was. -/
theorem observe_put (laws : StateLaws σ) {s t : Store} {p : Place} {h : Option Held} (hw : s.put p h = some t)
    (idx : String → Option Int) : ∀ (obs : ObservationPath) (vp : Path) (ty : σ.Ty) (z : Place),
      PartsApart p vp z (observePath σ idx obs vp ty (ownedAt s z) false) →
      observePath σ idx obs vp ty (ownedAt t z) false = observePath σ idx obs vp ty (ownedAt s z) false := by
  intro obs
  induction obs with
  | nil =>
    intro vp ty z H
    rw [observe_nil] at H
    have ho := partApart_overlaps (H _ List.mem_cons_self [] (List.append_nil vp).symm) rfl
    rw [List.append_nil] at ho
    rw [ownedAt_put hw ho]
  | cons step rest ih =>
    intro vp ty z H
    have hcov : p.covers z = false := covers_of_partsApart H (by
      obtain ⟨part, hm, _, hs⟩ := observe_head idx (step :: rest) vp ty (ownedAt s z)
      exact ⟨part, hm, hs⟩)
    cases hs : ownedAt s z with
    | none => rw [shape_put_none hw hcov hs]
    | some a =>
      obtain ⟨b, ht, tag, size⟩ := shape_put_some hw hcov hs
      rw [ht]
      rw [hs] at H
      have under : ∀ (q : Path) (el : σ.Ty),
          PartsApart p vp z (observePath σ idx rest (vp ++ q) el (a.at? q) false) →
          observePath σ idx rest (vp ++ q) el (b.at? q) false =
            observePath σ idx rest (vp ++ q) el (a.at? q) false := by
        intro q el hu
        have ha : a.at? q = ownedAt s ⟨z.root, z.path ++ q⟩ := by
          rw [ownedAt_suffix, hs]
          rfl
        have hb : b.at? q = ownedAt t ⟨z.root, z.path ++ q⟩ := by
          rw [ownedAt_suffix, ht]
          rfl
        rw [ha] at hu ⊢
        rw [hb]
        exact ih (vp ++ q) el ⟨z.root, z.path ++ q⟩ (partsApart_under q hu)
      have index : ∀ i, PartsApart p vp z (observePath σ idx (.index i :: rest) vp ty (some a) false) →
          observePath σ idx (.index i :: rest) vp ty (some b) false =
            observePath σ idx (.index i :: rest) vp ty (some a) false := by
        intro i hi
        cases he : σ.element ty with
        | none =>
          rw [step_index_none idx i rest vp ty (some b) false he, step_index_none idx i rest vp ty (some a) false he]
        | some el =>
          rw [step_index idx i rest vp ty el (some a) false he] at hi
          obtain ⟨hl, hd⟩ := deps_put laws hw hs ht tag size (.slot i)
            (partsApart_mono hi fun _ hx => List.mem_append_left _ hx)
          have hsl : slotOf σ false ty (some b) i = slotOf σ false ty (some a) i := Eq.symm hl.2
          rw [step_index idx i rest vp ty el (some b) false he, step_index idx i rest vp ty el (some a) false he,
            hd, hsl]
          cases hk : slotOf σ false ty (some a) i with
          | none => rfl
          | some k =>
            rw [hk] at hi
            exact congrArg (fun l => layoutWords σ false vp ty (some a) (.slot i) ++
                ({ absentPart vp with number := some (Int.ofNat k) } :: l))
              (under (slotAt σ false ty k) el
                (partsApart_mono hi fun _ hx => List.mem_append_right _ (List.mem_cons_of_mem _ hx)))
      have stored : ∀ k, PartsApart p vp z (storedParts σ idx rest vp ty (some a) false k) →
          storedParts σ idx rest vp ty (some b) false k = storedParts σ idx rest vp ty (some a) false k := by
        intro k hk
        cases he : σ.element ty with
        | none => rw [stored_none idx rest vp ty (some b) false k he, stored_none idx rest vp ty (some a) false k he]
        | some el =>
          rw [stored_whole idx rest vp ty el a k he] at hk
          have hu := under (σ.toRelSetting.slotPath ty k) el
            (partsApart_mono hk fun _ hx => List.mem_cons_of_mem _ hx)
          rw [stored_whole idx rest vp ty el b k he, stored_whole idx rest vp ty el a k he, hu]
      have selected : ∀ sel k, PartsApart p vp z (selectedParts σ idx rest vp ty (some a) false sel k) →
          selectedParts σ idx rest vp ty (some b) false sel k =
            selectedParts σ idx rest vp ty (some a) false sel k := by
        intro sel k hk
        cases sel with
        | interval lo hi => exact index _ hk
        | whole | measure _ | page _ | segment _ | window _ | all => exact stored k hk
      cases step with
      | missing => simp only [observePath]
      | field f =>
        cases hf : σ.field ty f with
        | none =>
          rw [step_field_none idx f rest vp ty (some b) false hf, step_field_none idx f rest vp ty (some a) false hf]
        | some e =>
          obtain ⟨i, el⟩ := e
          rw [step_field idx f rest vp ty el i (some a) false hf] at H
          rw [step_field idx f rest vp ty el i (some b) false hf, step_field idx f rest vp ty el i (some a) false hf]
          exact under [i] el H
      | payload vn f =>
        rw [step_payload] at H
        rw [step_payload, step_payload]
        simp only [Option.bind_some] at H ⊢
        rw [← tag]
        congr 1
        have H' := partsApart_mono H fun _ hx => List.mem_cons_of_mem _ hx
        cases hv : σ.variants ty with
        | none => rfl
        | some vs =>
          cases hf : σ.payloadField ty vn f with
          | none => rfl
          | some e =>
            obtain ⟨i, el⟩ := e
            simp only [hv, hf] at H' ⊢
            split
            · rename_i hc
              rw [ite_eq_left hc] at H'
              exact under [i] el H'
            · rfl
      | measure m =>
        rw [step_measure] at H
        obtain ⟨hl, hd⟩ := deps_put laws hw hs ht tag size (.measure m)
          (partsApart_mono H fun _ hx => List.mem_append_left _ hx)
        have h1 : σ.measurePath ty a m = σ.measurePath ty b m := hl.2.1
        have h2 : σ.measure ty m a = σ.measure ty m b := hl.2.2
        rw [step_measure, step_measure, hd]
        simp only [Option.bind_some]
        rw [h1, h2]
      | index i => exact index i H
      | every =>
        rw [step_every] at H
        obtain ⟨hl, hd⟩ := deps_put laws hw hs ht tag size (.measure "len")
          (partsApart_mono H fun _ hx => List.mem_append_left _ hx)
        have h2 : countOf σ false ty (some b) = countOf σ false ty (some a) := Eq.symm hl.2.2
        rw [step_every, step_every, hd, h2]
        congr 2
        exact flatMap_same _ fun i hi => index _ (partsApart_mono H fun _ hx =>
          List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨i, hi, hx⟩)))
      | group sel =>
        rw [step_group] at H
        have hg : positionsOf σ idx false ty (some b) sel = positionsOf σ idx false ty (some a) sel ∧
            positionWords σ idx false vp ty (some b) sel = positionWords σ idx false vp ty (some a) sel := by
          have hdeps := partsApart_mono H fun _ hx => List.mem_append_left _ hx
          cases sel with
          | interval lo hi => exact ⟨rfl, rfl⟩
          | whole | measure _ | page _ | segment _ | window _ | all =>
            obtain ⟨hl, hd⟩ := deps_put laws hw hs ht tag size (.group idx _) hdeps
            exact ⟨Eq.symm (group_slots hl), hd⟩
        rw [step_group, step_group, hg.1, hg.2]
        congr 1
        cases ho : positionsOf σ idx false ty (some a) sel with
        | none => rfl
        | some offs =>
          rw [ho] at H
          show absentPart vp :: offs.flatMap _ = absentPart vp :: offs.flatMap _
          congr 1
          exact flatMap_same _ fun i hi => selected sel i (partsApart_mono H fun _ hx =>
            List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨i, hi, hx⟩)))

/-! ## A range's projection across a put -/

/-- The observation of a range's captured elements across a put, each part
an element's or below one. -/
theorem observe_put_range (laws : StateLaws σ) {s t : Store} {p : Place} {h : Option Held}
    (hw : s.put p h = some t) (idx : String → Option Int) (obs : ObservationPath) (b : RunBase) (es : List Place)
    {ks : List Place} {ty el : σ.Ty} (he : σ.element ty = some el)
    (H : ∀ part ∈ observePath σ idx obs [] ty (some (projectRange s es)) true, ∀ z,
      physicalObservation (.range b es ks) part = some z → PartApart p z part) :
    observePath σ idx obs [] ty (some (projectRange t es)) true =
      observePath σ idx obs [] ty (some (projectRange s es)) true := by
  have hcount : (projectRange t es).partCount = (projectRange s es).partCount := by
    show (projectSlots t es).length = (projectSlots s es).length
    rw [projectSlots_length, projectSlots_length]
  have elem : ∀ (st' : Store) (i : Nat), (projectRange st' es).at? [i] = es[i]?.bind (ownedAt st') := by
    intro st' i
    rw [projectRange_at]
    cases es[i]? with
    | none => rfl
    | some q =>
      simp only [Option.bind_some, List.append_nil]
  have under : ∀ (rest : ObservationPath) (i : Nat) (el' : σ.Ty),
      (∀ part ∈ observePath σ idx rest [i] el' ((projectRange s es).at? [i]) false, ∀ z,
        physicalObservation (.range b es ks) part = some z → PartApart p z part) →
      observePath σ idx rest [i] el' ((projectRange t es).at? [i]) false =
        observePath σ idx rest [i] el' ((projectRange s es).at? [i]) false := by
    intro rest i el' hu
    rw [elem] at hu
    rw [elem, elem]
    cases hi : es[i]? with
    | none => rfl
    | some q =>
      rw [hi] at hu
      refine observe_put laws hw idx rest [i] el' q fun part hm s' hp => hu part hm _ ?_
      have hp' : part.path = i :: s' := hp
      simp only [physicalObservation, hp', hi, Option.map_some]
  -- A range's projection reads no layout.
  have bare : ∀ w q, layoutWords σ true [] ty w q = [] := by
    intro w q
    cases w <;> rfl
  cases obs with
  | nil =>
    simp only [observePath, he, ↓reduceIte, hcount]
    apply List.map_congr_left
    intro i hi
    have hv : (projectRange t es).at? [i] = (projectRange s es).at? [i] := by
      apply projectRange_put_apart hw es i []
      intro q hq
      let elt : ObservedPart :=
        { path := [] ++ [i]
          value := (projectRange s es).at? [i]
          typed := ((projectRange s es).at? [i]).all fun x => typedHeld σ (.owned x) el }
      refine partApart_overlaps (part := elt) (H elt ?_ _ ?_) rfl
      · simp only [observePath, he, ↓reduceIte]
        exact List.mem_map.2 ⟨i, hi, rfl⟩
      · simp only [elt, physicalObservation, List.nil_append, hq, Option.map_some]
    simp only [hv]
  | cons step rest =>
    have index : ∀ i, (∀ part ∈ observePath σ idx (.index i :: rest) [] ty (some (projectRange s es)) true, ∀ z,
          physicalObservation (.range b es ks) part = some z → PartApart p z part) →
        observePath σ idx (.index i :: rest) [] ty (some (projectRange t es)) true =
          observePath σ idx (.index i :: rest) [] ty (some (projectRange s es)) true := by
      intro i hi
      have hs : slotOf σ true ty (some (projectRange t es)) i = slotOf σ true ty (some (projectRange s es)) i := by
        simp only [slotOf, Option.bind_some, ↓reduceIte, hcount]
      rw [step_index idx i rest [] ty el _ true he, bare, List.nil_append] at hi
      rw [step_index idx i rest [] ty el (some (projectRange t es)) true he,
        step_index idx i rest [] ty el (some (projectRange s es)) true he, bare, bare, List.nil_append,
        List.nil_append, hs]
      cases hk : slotOf σ true ty (some (projectRange s es)) i with
      | none => rfl
      | some k =>
        rw [hk] at hi
        exact congrArg (fun l => { absentPart [] with number := some (Int.ofNat k) } :: l)
          (under rest k el fun part hm => hi part (List.mem_cons_of_mem _ hm))
    have stored : ∀ k, (∀ part ∈ storedParts σ idx rest [] ty (some (projectRange s es)) true k, ∀ z,
          physicalObservation (.range b es ks) part = some z → PartApart p z part) →
        storedParts σ idx rest [] ty (some (projectRange t es)) true k =
          storedParts σ idx rest [] ty (some (projectRange s es)) true k := by
      intro k hk
      rw [stored_range idx rest ty el _ k he] at hk
      rw [stored_range idx rest ty el _ k he, stored_range idx rest ty el _ k he, hcount]
      split
      · rename_i hc
        rw [ite_eq_left hc] at hk
        rw [under rest k el fun part hm => hk part (List.mem_cons_of_mem _ hm)]
      · rfl
    have selected : ∀ sel k, (∀ part ∈ selectedParts σ idx rest [] ty (some (projectRange s es)) true sel k, ∀ z,
          physicalObservation (.range b es ks) part = some z → PartApart p z part) →
        selectedParts σ idx rest [] ty (some (projectRange t es)) true sel k =
          selectedParts σ idx rest [] ty (some (projectRange s es)) true sel k := by
      intro sel k hk
      cases sel with
      | interval lo hi => exact index _ hk
      | whole | measure _ | page _ | segment _ | window _ | all => exact stored k hk
    cases step with
    | missing => simp only [observePath]
    | field f =>
      cases hf : σ.field ty f with
      | none => rw [step_field_none idx f rest [] ty _ true hf, step_field_none idx f rest [] ty _ true hf]
      | some e =>
        obtain ⟨i, el'⟩ := e
        rw [step_field idx f rest [] ty el' i _ true hf] at H
        rw [step_field idx f rest [] ty el' i (some (projectRange t es)) true hf,
          step_field idx f rest [] ty el' i (some (projectRange s es)) true hf]
        exact under rest i el' H
    | payload vn f =>
      rw [step_payload] at H
      rw [step_payload, step_payload]
      simp only [Option.bind_some] at H ⊢
      have htag : (projectRange t es).tag? = (projectRange s es).tag? := rfl
      rw [htag]
      congr 1
      have H' := fun part hm => H part (List.mem_cons_of_mem _ hm)
      cases hv : σ.variants ty with
      | none => rfl
      | some vs =>
        cases hf : σ.payloadField ty vn f with
        | none => rfl
        | some e =>
          obtain ⟨i, el'⟩ := e
          simp only [hv, hf] at H' ⊢
          split
          · rename_i hc
            rw [ite_eq_left hc] at H'
            exact under rest i el' H'
          · rfl
    | measure m =>
      rw [step_length, step_length]
      simp only [Option.map_some, hcount]
    | index i => exact index i H
    | every =>
      have hn : countOf σ true ty (some (projectRange t es)) = countOf σ true ty (some (projectRange s es)) := by
        simp only [countOf, Option.bind_some, ↓reduceIte, hcount]
      rw [step_every, bare, List.nil_append] at H
      rw [step_every, step_every, bare, bare, List.nil_append, List.nil_append, hn]
      congr 1
      exact flatMap_same _ fun i hi => index _ fun part hm =>
        H part (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨i, hi, hm⟩))
    | group sel =>
      have noWords : ∀ w, positionWords σ idx true [] ty w sel = [] := by
        intro w
        cases sel <;> first | rfl | exact bare w _
      rw [step_group, noWords, List.nil_append] at H
      have hg : positionsOf σ idx true ty (some (projectRange t es)) sel =
          positionsOf σ idx true ty (some (projectRange s es)) sel := by
        cases sel with
        | interval lo hi => rfl
        | whole | measure _ | page _ | segment _ | window _ | all =>
          exact laws.projection_row_slots ty el _ _ _ idx he hcount
      rw [step_group, step_group, noWords, noWords, List.nil_append, List.nil_append, hg]
      cases ho : positionsOf σ idx true ty (some (projectRange s es)) sel with
      | none => rfl
      | some offs =>
        rw [ho] at H
        show absentPart [] :: offs.flatMap _ = absentPart [] :: offs.flatMap _
        congr 1
        exact flatMap_same _ fun i hi => selected sel i fun part hm =>
          H part (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨i, hi, hm⟩))

/-- An observation through a capture across a put that leaves each part, at
its place in the store, as it was. -/
theorem captured_put (laws : StateLaws σ) {s t : Store} {p : Place} {h : Option Held} (hw : s.put p h = some t)
    (idx : String → Option Int) (obs : ObservationPath) {ty : σ.Ty} {mode : Option RangeMode} {entry : Store}
    {q : Place} {c : Held} (hct : captureTyped σ ty mode entry q c = true)
    (H : ∀ part ∈ observePath σ idx obs [] ty (captureContents s c) mode.isSome, ∀ z,
      physicalObservation c part = some z → PartApart p z part) :
    observePath σ idx obs [] ty (captureContents t c) mode.isSome =
      observePath σ idx obs [] ty (captureContents s c) mode.isSome := by
  cases c with
  | owned w => cases hct
  | ref q' =>
    simp only [captureTyped, Bool.and_eq_true] at hct
    have hm : mode.isSome = false := by
      cases mode with
      | none => rfl
      | some _ => cases hct.1.1
    rw [hm] at H ⊢
    refine observe_put laws hw idx obs [] ty q' fun part hp s' hs => H part hp _ ?_
    have hs' : part.path = s' := hs
    simp only [physicalObservation, hs']
  | range b es ks =>
    simp only [captureTyped, Bool.and_eq_true] at hct
    have hm : mode.isSome = true := hct.1.1.1.1
    rw [hm] at H ⊢
    cases he : σ.element ty with
    | none =>
      have hel := hct.2
      rw [he] at hel
      cases hel
    | some el => exact observe_put_range laws hw idx obs b es he H

/-- The activation's entry store holds, at the place of each parameter the
other formals' observations read, what the contents `memo` give the
parameter's version at entry. A parameter's root keeps this while the state
has it (`inputsHeld_of_roots`); once it has left scope nothing else says
where the parameter was. -/
def InputsHeld {σ : StateSetting} (st : State σ) (a : ArrivalAt σ) (memo : List (String × Option Held))
    (root : String) : Prop :=
  ∀ r ∈ st.roots, r.1 ≠ root → ∀ d, st.formal? r.1 = some d → ∀ x ∈ d.parameter :: d.params,
    (a.place x).bind a.entry.get? = contentIn memo (entryVerName x)

/-- Parameters that are ordinary roots of a covering state, with their
versions at entry, hold what `InputsHeld` asks. -/
theorem inputsHeld_of_roots {st : State σ} {a : ArrivalAt σ} {v : SValuation} {root : String}
    (hc : CoversUnder σ st a v)
    (hp : ∀ r ∈ st.roots, r.1 ≠ root → ∀ d, st.formal? r.1 = some d → ∀ x ∈ d.parameter :: d.params,
      ∃ ver, (x, ver) ∈ st.roots ∧ st.formal? x = none ∧ st.has (entryVerName x) = true) :
    InputsHeld st a (evalAll σ v st) root := by
  intro r hr hne d hd x hx
  obtain ⟨ver, hm, hf, hh⟩ := hp r hr hne d hd x hx
  obtain ⟨p, hpl, hag⟩ := hc.2.2.2.1 (x, ver) hm
  unfold RootAgreement at hag
  simp only [hf] at hag
  have hpl' : a.place x = some p := hpl
  rw [hpl']
  exact (hag.2.2 hh).1

/-- The values `ArrivalAt.inputs` gives are those of the parameters. -/
theorem inputs_content {a : ArrivalAt σ} {memo : List (String × Option Held)} {d : FormalReads}
    (h : ∀ x ∈ d.params, (a.place x).bind a.entry.get? = contentIn memo (entryVerName x)) :
    ∀ x ∈ d.params, contentIn (a.inputs d) (entryVerName x) = contentIn memo (entryVerName x) := by
  unfold ArrivalAt.inputs
  generalize d.params = ps at h
  induction ps with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    intro x hx
    rw [List.map_cons]
    by_cases he : entryVerName x = entryVerName y
    · rw [he, contentIn_cons_self]
      exact h y List.mem_cons_self
    · rw [contentIn_cons_ne _ _ he]
      rcases List.mem_cons.1 hx with rfl | hx
      · exact absurd rfl he
      · exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) x hx

/-- One put at a place apart from what every root but `root` reads keeps
what the state reads, `root` left out. -/
theorem readsKept_put (laws : StateLaws σ) {st : State σ} {a a' : ArrivalAt σ} {v : SValuation} {root : String}
    {p : Place} {h : Option Held} (hc : CoversUnder σ st a v) (hin : InputsHeld st a (evalAll σ v st) root)
    (hw : a.store.put p h = some a'.store) (ha : PlaceApart st a root p) :
    ReadsKept st (evalAll σ v st) a a' (· == root) := by
  intro r hr hex q hq
  have hex' : (r.1 == root) = false := hex
  have hne : r.1 ≠ root := by simpa using hex'
  have hap := List.all_eq_true.1 (show st.roots.all _ = true from ha) r hr
  dsimp only at hap
  rw [hex', Bool.false_or] at hap
  obtain ⟨q', hq', hag⟩ := hc.2.2.2.1 r hr
  rw [hq] at hq'
  cases hq'
  unfold RootAgreement at hag
  cases hf : st.formal? r.1 with
  | none =>
    simp only [hf, hq, Option.all_some] at hap
    apply get?_put_apart hw
    rw [overlaps_comm]
    simpa using hap
  | some d =>
    simp only [hf] at hap hag
    intro c ty hcap hty
    obtain ⟨hct, hsame, cur, hcur, hst⟩ := formalAgreement_capture hag hcap hty
    have htc : ty = cur := laws.same_ty _ _ hst
    subst htc
    have hins := hin r hr hne d hf
    have hacap : a.capture d = some c :=
      (hins d.parameter List.mem_cons_self).trans (sameHeld_eq hsame).symm
    have hidx := frozenIndex_eq (st := st) (st' := st) (d := d) a.entry
      fun x hx => ⟨rfl, inputs_content (fun y hy => hins y (List.mem_cons_of_mem _ hy)) x hx⟩
    unfold protectedApart at hap
    simp only [hacap, hcur, observed, observedEach, hidx, List.all_eq_true, List.mem_flatten, List.mem_map,
      Bool.and_eq_true, Bool.false_and, Bool.false_or] at hap
    have separated : ∀ path ∈ d.regions σ (frozenIndex st a.entry (evalAll σ v st) d) false,
        ∀ part ∈ observePath σ (fun x => frozenIndex st a.entry (evalAll σ v st) d (.name x))
          path [] ty (captureContents a.store c) d.mode.isSome,
          ∀ z, physicalObservation c part = some z → PartApart p z part := by
      intro path hpath part hm z hz
      have hpart := (hap part ⟨_, ⟨path, hpath, rfl⟩, hm⟩).2
      rw [hz] at hpart
      unfold PartApart
      split
      · rename_i hpre
        have h' : (if part.prefixOnly = true then !p.covers z else !z.overlaps p) = true := hpart
        rw [ite_eq_left hpre] at h'
        simpa using h'
      · rename_i hpre
        have h' : (if part.prefixOnly = true then !p.covers z else !z.overlaps p) = true := hpart
        rw [ite_eq_right hpre] at h'
        rw [overlaps_comm]
        simpa using h'
    refine ⟨?_, ?_, fun hnr hne => ?_⟩
    case refine_2 =>
      apply ordinaryParents_put hw
      intro ps mem
      obtain ⟨path, hpath, rfl⟩ := List.mem_map.1 mem
      exact separated path hpath
    case refine_3 =>
      cases c with
      | owned _ => cases hct
      | range b es ks => exact absurd rfl (hnr b es ks)
      | ref q' ks =>
        have hm : d.mode.isSome = false := by
          simp only [captureTyped, Bool.and_eq_true] at hct
          rw [Option.isNone_iff_eq_none.1 hct.1.1]
          rfl
        obtain ⟨parts, hparts⟩ := List.exists_mem_of_ne_nil _ hne
        unfold observedEach at hparts
        dsimp only at hparts
        obtain ⟨path, hpath, rfl⟩ := List.mem_map.1 hparts
        obtain ⟨part, hpm⟩ := List.exists_mem_of_ne_nil _ (observePath_ne
          (fun x => frozenIndex st a.entry (evalAll σ v st) d (.name x)) hm path [] ty
          (captureContents a.store (.ref q' ks)))
        have h2 := (hap part ⟨_, ⟨path, hpath, rfl⟩, hpm⟩).2
        have hz : physicalObservation (.ref q' ks) part = some ⟨q'.root, q'.path ++ part.path⟩ := by
          simp only [physicalObservation]
        rw [hz] at h2
        have hcov : p.covers ⟨q'.root, q'.path ++ part.path⟩ = false := by
          have h' : (if part.prefixOnly = true then !p.covers ⟨q'.root, q'.path ++ part.path⟩
            else !(Place.mk q'.root (q'.path ++ part.path)).overlaps p) = true := h2
          split at h'
          · simpa using h'
          · rw [overlaps_comm] at h'
            have h'' : p.overlaps ⟨q'.root, q'.path ++ part.path⟩ = false := by simpa using h'
            unfold Place.overlaps at h''
            exact (Bool.or_eq_false_iff.1 h'').1
        have hz0 : p.covers q' = false := by
          cases hcq : p.covers q' with
          | false => rfl
          | true =>
            obtain ⟨hr1, hpre⟩ := covers_iff.1 hcq
            have h3 : p.covers ⟨q'.root, q'.path ++ part.path⟩ = true :=
              covers_iff.2 ⟨hr1, hpre.trans (List.prefix_append _ _)⟩
            rw [hcov] at h3
            cases h3
        exact ⟨(inRange_put hw hz0 ty).1, fun ty' => (inRange_put hw hz0 ty').2⟩
    unfold observedEach
    dsimp only
    apply List.map_congr_left
    intro path hpath
    exact captured_put laws hw _ path hct (separated path hpath)

/-! ## A place for a root no node names -/

theorem nodeContent_place (v : SValuation) (g : String → Option Place) {root : String}
    (hg : ∀ r, r ≠ root → g r = v.place r) (memo : List (String × Option Held)) (tyOf : String → Option σ.Ty)
    (n : SNode σ) (hn : root ∉ n.placeRoots) :
    nodeContent σ { v with place := g } memo tyOf n = nodeContent σ v memo tyOf n := by
  have ne : ∀ r ∈ n.placeRoots, r ≠ root := fun r hr he => hn (he ▸ hr)
  obtain ⟨nm, kind, ty⟩ := n
  cases kind with
  | val sv =>
    cases sv with
    | refRead reads selection =>
      exact refRead_place (v := v) (v' := { v with place := g }) rfl nm ty reads selection memo tyOf fun r hr src hs =>
        hg src.root (ne src.root (List.mem_flatMap.2 ⟨r, hr, by simp [hs]⟩))
    | slot ver src path =>
      have h := hg src.root (ne src.root (by simp [SNode.placeRoots]))
      simp only [nodeContent, RangeSource.read, h]
    | projection ver src =>
      have h := hg src.root (ne src.root (by simp [SNode.placeRoots]))
      simp only [nodeContent, h]
    | ref ts =>
      have hs : RefTarget.selected { v with place := g } memo = RefTarget.selected v memo := rfl
      cases hf : ts.find? (RefTarget.selected v memo) with
      | none => simp only [nodeContent, hs, hf]
      | some t =>
        have h := given_congr (σ := σ) (v := { v with place := g }) (v' := v) (memo := memo) (memo' := memo)
          (tyOf := tyOf) (tyOf' := tyOf) (name := nm) t (hg t.root (ne t.root (show t.root ∈ ts.map (·.root) from
            List.mem_map.2 ⟨t, List.mem_of_find?_eq_some hf, rfl⟩))) rfl (fun _ _ => rfl) (fun _ _ => rfl)
        simp only [nodeContent, hs, hf, h]
    | summary ts =>
      have hs : RefTarget.selected { v with place := g } memo = RefTarget.selected v memo := rfl
      have ha : activeChoice { v with place := g } memo ts = activeChoice v memo ts := rfl
      cases hf : ts.find? (RefTarget.selected v memo) with
      | none => simp only [nodeContent, hs, hf]
      | some t =>
        have h := given_congr (σ := σ) (v := { v with place := g }) (v' := v) (memo := memo) (memo' := memo)
          (tyOf := tyOf) (tyOf' := tyOf) (name := nm) t (hg t.root (ne t.root (show t.root ∈ ts.map (·.root) from
            List.mem_map.2 ⟨t, List.mem_of_find?_eq_some hf, rfl⟩))) rfl (fun _ _ => rfl) (fun _ _ => rfl)
        simp only [nodeContent, hs, hf, ha, h]
    | handed call =>
      have h := tableGives_congr (σ := σ) (v := { v with place := g }) (v' := v) (memo := memo) (memo' := memo)
        (tyOf := tyOf) (tyOf' := tyOf) call (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun t ht => hg t.src.root (ne t.src.root (List.mem_map.2 ⟨t, ht, rfl⟩)))
      simp only [nodeContent, h] <;> rfl
    | _ => rfl
  | ver vr =>
    cases vr with
    | slots old src path wk =>
      have h := hg src.root (ne src.root (by simp [SNode.placeRoots]))
      simp only [nodeContent, h]
    | region old before src row =>
      have h := hg src.root (ne src.root (by simp [SNode.placeRoots]))
      simp only [nodeContent, h]
    | stored old call k t =>
      have h := tablePuts_congr (σ := σ) (v := { v with place := g }) (v' := v) (memo := memo) (memo' := memo)
        (tyOf := tyOf) (tyOf' := tyOf) call k t (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun t ht => hg t.src.root (ne t.src.root (List.mem_cons_of_mem _ (List.mem_map.2 ⟨t, ht, rfl⟩))))
        (fun _ _ => rfl) rfl (hg t.src.root (ne t.src.root List.mem_cons_self))
      have hl := tableLacks_congr (σ := σ) (v := { v with place := g }) (v' := v) (memo := memo) (memo' := memo)
        (tyOf := tyOf) (tyOf' := tyOf) call k t (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun t ht => hg t.src.root (ne t.src.root (List.mem_cons_of_mem _ (List.mem_map.2 ⟨t, ht, rfl⟩))))
        (fun _ _ => rfl) (fun _ _ => rfl) rfl (hg t.src.root (ne t.src.root List.mem_cons_self))
      simp only [nodeContent, h, hl]
    | _ => rfl

theorem foldMemo_place (v : SValuation) (g : String → Option Place) {root : String}
    (hg : ∀ r, r ≠ root → g r = v.place r) (tyOf : String → Option σ.Ty) :
    ∀ (ns : List (SNode σ)), (∀ n ∈ ns, root ∉ n.placeRoots) →
      foldMemo σ { v with place := g } tyOf ns = foldMemo σ v tyOf ns
  | [], _ => rfl
  | n :: ns, h => by
    have ih := foldMemo_place v g hg tyOf ns fun m hm => h m (List.mem_cons_of_mem _ hm)
    have hn : ∀ memo, evalNode σ { v with place := g } memo tyOf n = evalNode σ v memo tyOf n := by
      intro memo
      unfold evalNode
      rw [nodeContent_place v g hg memo tyOf n (h n List.mem_cons_self)]
    rw [foldMemo_cons, foldMemo_cons, ih, hn]

/-- A root no node of a state names can be given any place without changing
a node's content. -/
theorem evalAll_place_fresh (v : SValuation) (g : String → Option Place) {root : String}
    (hg : ∀ r, r ≠ root → g r = v.place r) (st : State σ) (hoff : ∀ n ∈ st.nodes, root ∉ n.placeRoots) :
    evalAll σ { v with place := g } st = evalAll σ v st :=
  foldMemo_place v g hg st.tyOf st.nodes hoff

/-! ## Formal roots -/

/-- A formal root is one `known` lists and no name in scope reads. -/
theorem formal?_eq (st : State σ) (r : String) :
    st.formal? r = if st.names.any (·.2 == r) then none else st.known.lookup r := by
  unfold State.formal?
  cases st.known with
  | nil => simp
  | cons k ks => cases st.names.any (·.2 == r) <;> rfl

/-! ## States that add facts alone -/

/-- A state is another with facts added, each of a name the first has no
fact of and with a property `P`. -/
structure AddsFacts (P : Fact → Prop) (st st' : State σ) : Prop where
  shape : ∃ fs, st' = { st with facts := fs }
  keeps : ∀ f ∈ st.facts, f ∈ st'.facts
  new : ∀ f ∈ st'.facts, f ∈ st.facts ∨ (st.facts.all (·.id != f.id) = true ∧ P f)

namespace AddsFacts

variable {P : Fact → Prop}

theorem refl (st : State σ) : AddsFacts P st st :=
  ⟨⟨st.facts, rfl⟩, fun _ h => h, fun _ h => Or.inl h⟩

theorem trans {st st' st'' : State σ} (h : AddsFacts P st st') (h' : AddsFacts P st' st'') :
    AddsFacts P st st'' := by
  refine ⟨?_, fun f hf => h'.keeps f (h.keeps f hf), fun f hf => ?_⟩
  · obtain ⟨fs, rfl⟩ := h.shape
    obtain ⟨gs, rfl⟩ := h'.shape
    exact ⟨gs, rfl⟩
  · rcases h'.new f hf with hm | ⟨hall, hP⟩
    · exact h.new f hm
    · exact Or.inr ⟨List.all_eq_true.2 fun g hg => List.all_eq_true.1 hall g (h.keeps g hg), hP⟩

theorem nodes {st st' : State σ} (h : AddsFacts P st st') : st'.nodes = st.nodes := by
  obtain ⟨fs, rfl⟩ := h.shape
  rfl

theorem addFact (st : State σ) (id : String) (c : Cond) (s : Stated) (src : FactSource)
    (route : Option (String × String))
    (hP : P { id, cond := c, stated := s, source := src, route }) :
    AddsFacts P st (st.addFact id c s src route) := by
  unfold State.addFact
  split
  · exact refl st
  · rename_i hid
    refine ⟨⟨_, rfl⟩, fun f hf => List.mem_append_left _ hf, fun f hf => ?_⟩
    rcases List.mem_append.1 hf with hf | hf
    · exact Or.inl hf
    · rw [List.mem_singleton] at hf
      subst hf
      exact Or.inr ⟨List.all_eq_true.2 fun g hg =>
        bne_iff_ne.2 fun he => hid (List.any_eq_true.2 ⟨g, hg, beq_iff_eq.2 he⟩), hP⟩

theorem addRead (st : State σ) (id : String) (c : Cond) (s : Stated) (src : FactSource)
    (route : Option (String × String))
    (hP : P { id, cond := c, stated := s, source := src, route }) :
    AddsFacts P st (st.addRead id c s src route) := by
  unfold State.addRead
  split
  · exact addFact st id c s src route hP
  · exact refl st

theorem foldl {α : Type} (g : State σ → α → State σ) :
    ∀ (l : List α), (∀ s x, x ∈ l → AddsFacts P s (g s x)) → ∀ s, AddsFacts P s (l.foldl g s)
  | [], _, s => refl s
  | x :: l, hg, s => by
    rw [List.foldl_cons]
    exact (hg s x List.mem_cons_self).trans
      (foldl g l (fun s y hy => hg s y (List.mem_cons_of_mem _ hy)) (g s x))

/-- Facts true in the frame of the state's values keep the arrival covered. -/
theorem covers {st st' : State σ} (h : AddsFacts P st st') {a : ArrivalAt σ} {v : SValuation}
    (hc : CoversUnder σ st a v)
    (hn : ∀ f ∈ st'.facts, st.facts.all (·.id != f.id) = true → P f → FactTrue st a v f) :
    CoversUnder σ st' a v := by
  have hnew := h.new
  obtain ⟨fs, rfl⟩ := h.shape
  obtain ⟨ht, hp, hch, hr, hf⟩ := hc
  refine ⟨ht, hp, hch, hr, ?_⟩
  intro f hm hh
  rcases hnew f hm with hold | ⟨hall, hP⟩
  · exact hf f hold hh
  · exact hn f hm hall hP hh

end AddsFacts

theorem actOutput_same {st : State σ} {act : Act σ} (v : SValuation) : ActOutput st act v v :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-! ## A root's leaving scope and a selection's arm -/

/-- A root leaves scope: the state after covers the arrival under the valuation
the state before does. -/
theorem leave_covers_at {st : State σ} {a : ArrivalAt σ} {v : SValuation} (root : String) (hc : CoversUnder σ st a v) :
    CoversUnder σ (st.leave root) a v := by
  obtain ⟨ht, hp, hch, hr, hf⟩ := hc
  have hev : evalAll σ v (st.leave root) = evalAll σ v st := evalAll_of_nodes v rfl
  refine ⟨ht, hp, hch, ?_, ?_⟩
  · intro r hm
    obtain ⟨hold, hne⟩ := List.mem_filter.1 (show r ∈ st.roots.filter (·.1 != root) from hm)
    have hne' : r.1 ≠ root := by simpa using hne
    obtain ⟨p, hpl, hag⟩ := hr r hold
    refine ⟨p, hpl, ?_⟩
    have hform : (st.leave root).formal? r.1 = st.formal? r.1 := by
      rw [formal?_eq, formal?_eq]
      have hk : (st.leave root).known.lookup r.1 = st.known.lookup r.1 := lookup_filter_ne root r.1 hne' st.known
      have hn : (st.leave root).names.any (·.2 == r.1) = st.names.any (·.2 == r.1) := by
        show (st.names.filter (·.2 != root)).any (·.2 == r.1) = _
        rw [List.any_filter]
        congr 1
        funext e
        cases he : e.2 == r.1 with
        | false => simp
        | true =>
          have : e.2 ≠ root := by
            rw [beq_iff_eq.1 he]
            exact hne'
          simp [this]
      rw [hk, hn]
    rw [hev]
    unfold RootAgreement at hag ⊢
    rw [hform]
    exact hag
  · intro f hm hh
    rw [hev]
    exact hf f hm hh

theorem leave_covers {st : State σ} {a a' : ArrivalAt σ} {v : SValuation} {root : String}
    (hw : st.WellFormed = true) (hcov : CoversUnder σ st a v) (hact : ActTaken σ st v a a' (.leave root)) :
    ∃ w, CoversUnder σ (st.perform (.leave root)) a' w ∧ ActOutput st (.leave root) v w := by
  obtain ⟨same, _⟩ := hact
  have hc : CoversUnder σ st a' v := by
    obtain ⟨ht, hp, hch, hr, hf⟩ := hcov
    rw [same]
    exact ⟨ht, hp, hch, hr, factsHold_of_agreement hw (fun _ _ => rfl) (fun _ _ h => h) (fun _ _ _ _ => rfl)
      (fun _ _ _ _ => rfl) hf⟩
  exact ⟨v, leave_covers_at root hc, actOutput_same v⟩

theorem arm_addsFacts (st : State σ) (s : String) (arms : List ArmPattern) (k : Nat) (site : String) :
    AddsFacts (fun f => f.source = .arm) st (st.arm s arms k site) := by
  unfold State.arm
  dsimp only
  split
  · exact AddsFacts.addFact st _ _ _ _ _ rfl
  · exact AddsFacts.addFact st _ _ _ _ _ rfl
  · apply AddsFacts.foldl
    intro st' x _
    obtain ⟨p, i⟩ := x
    cases p with
    | «variant» v => exact AddsFacts.addFact st' _ _ _ _ _ rfl
    | «literal» t => exact AddsFacts.addFact st' _ _ _ _ _ rfl
    | other => exact AddsFacts.refl st'
  · exact AddsFacts.refl st

theorem arm_covers {st : State σ} {a a' : ArrivalAt σ} {v : SValuation} {s : String} {arms : List ArmPattern}
    {k : Nat} {site : String} (hc : CoversUnder σ st a v) (hact : ActTaken σ st v a a' (.arm s arms k site)) :
    ∃ w, CoversUnder σ (st.perform (.arm s arms k site)) a' w ∧ ActOutput st (.arm s arms k site) v w := by
  obtain ⟨rfl, hf⟩ := hact
  refine ⟨v, (arm_addsFacts st s arms k site).covers hc fun f hm hall hsrc => ?_, actOutput_same v⟩
  exact fun _ => ⟨fun _ => hf f hm hall, fun ht => by rw [hsrc] at ht; cases ht⟩

/-! ## A branch's edge -/

/-- The root of the frame of a state's values a value with a content gives. -/
theorem value_entry {st : State σ} (hw : st.WellFormed = true) (v : SValuation) (entry now : Store)
    (history : σ.History) {x : String} (hx : st.isVal x = true) {h : Held}
    (hc : contentIn (evalAll σ v st) x = some h) :
    ∃ e, (frameOf σ st (evalAll σ v st) entry now history).lookup x = some e ∧ e.held = h ∧
      st.tyOf x = some e.ty := by
  obtain ⟨n, hn, rfl, sv, hk⟩ := isVal_mem hx
  have hnr := (wf_parts hw).1
  obtain ⟨nm, kind, ty⟩ := n
  dsimp only at hk hc ⊢
  subst hk
  refine ⟨{ name := nm, root := .binding ([], 0) nm, held := h, ty := ty }, ?_, rfl, tyOf_of_mem hnr hn⟩
  rw [frame_lookup _ _ _ _ hnr, node?_of_mem hnr hn]
  show frameEntry σ (evalAll σ v st) ⟨nm, .val sv, ty⟩ = _
  unfold frameEntry frameHeld
  dsimp only
  rw [hc]
  rfl

/-- The term a value is in a relation has the value's content. -/
theorem termOf_value {st : State σ} (hw : st.WellFormed = true) (v : SValuation) (entry now : Store)
    (history : σ.History) {x : String} (hx : st.isVal x = true) {w : Owned}
    (hc : contentValue (evalAll σ v st) x = some w) :
    evalVal σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now history) (st.termOf x) =
      some (Val.ofOwned w) := by
  obtain ⟨n, hn, rfl, sv, hk⟩ := isVal_mem hx
  exact evalVal_termOf hw hn hk (contentValue_some hc) entry now history

/-- What `statedBy` gives of a row, `sub` giving its operands' relations. -/
def rowStated (σ : StateSetting) (st : State σ) (r : String) (args : List String) (c : String)
    (sub : String → Rel) : Rel :=
  match σ.rowCmp r, σ.rowTruth r, args with
  | some op, _, [a, b] => .cmp op (st.termOf a) (st.termOf b)
  | _, some .bnot, [a] => .truth1 .bnot (sub a)
  | _, some t, [a, b] => .truth2 t (sub a) (sub b)
  | _, _, _ =>
    if σ.rowQuery r then .bare (.row r [] (args.foldr (fun a acc => .cons (st.termOf a) acc) .nil))
    else .isV (.name c) false "True"

theorem rowStated_cases (st : State σ) (r : String) (args : List String) (c : String) (sub : String → Rel) :
    (∃ op a b, σ.rowCmp r = some op ∧ args = [a, b] ∧
      rowStated σ st r args c sub = .cmp op (st.termOf a) (st.termOf b)) ∨
    (∃ a, σ.rowTruth r = some .bnot ∧ args = [a] ∧ rowStated σ st r args c sub = .truth1 .bnot (sub a)) ∨
    (∃ t a b, σ.rowTruth r = some t ∧ args = [a, b] ∧ rowStated σ st r args c sub = .truth2 t (sub a) (sub b)) ∨
    rowStated σ st r args c sub =
      (if σ.rowQuery r then .bare (.row r [] (args.foldr (fun a acc => .cons (st.termOf a) acc) .nil))
       else .isV (.name c) false "True") := by
  unfold rowStated
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨x, more⟩⟩⟩ <;> cases σ.rowCmp r <;> rcases σ.rowTruth r with _ | k <;>
    (try cases k) <;>
    first
      | exact Or.inl ⟨_, _, _, rfl, rfl, rfl⟩
      | exact Or.inr (Or.inl ⟨_, rfl, rfl, rfl⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl, rfl, rfl⟩))
      | exact Or.inr (Or.inr (Or.inr rfl))

theorem statedBy_row {st : State σ} {n : Nat} {c nm r : String} {args : List String} {ty : σ.Ty}
    (hn : st.node? (st.canon c) = some ⟨nm, .val (.row r args), ty⟩) :
    st.statedBy (n + 1) c = rowStated σ st r args (st.canon c) (st.statedBy n) := by
  rw [State.statedBy.eq_def]
  simp only [hn] <;> rfl

theorem bool_inj {a b : Bool} (h : Owned.bool a = Owned.bool b) : a = b := by
  cases a <;> cases b <;> simp [Owned.bool] at h ⊢

/-- The values of a row's operands, as the terms a relation reads them by. -/
theorem evalVals_operands {st : State σ} (hw : st.WellFormed = true) (v : SValuation) (entry now : Store)
    (history : σ.History) : ∀ (args : List String) (ws : List Owned), (∀ a ∈ args, st.isVal a = true) →
      args.mapM (contentValue (evalAll σ v st)) = some ws →
      evalVals σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now history)
        (args.foldr (fun a acc => .cons (st.termOf a) acc) .nil) = some (ws.map Val.ofOwned)
  | [], ws, _, h => by
    have hws : ws = [] := by simpa using h.symm
    subst hws
    rfl
  | a :: args, ws, hval, h => by
    cases hx : contentValue (evalAll σ v st) a with
    | none => simp [List.mapM_cons, hx] at h
    | some x =>
      cases hr : args.mapM (contentValue (evalAll σ v st)) with
      | none => simp [List.mapM_cons, hx, hr] at h
      | some xs =>
        have hws : ws = x :: xs := by simpa [List.mapM_cons, hx, hr] using h.symm
        subst hws
        have ha := hval a List.mem_cons_self
        have ht := termOf_value hw v entry now history ha hx
        have ih := evalVals_operands hw v entry now history args xs
          (fun b hb => hval b (List.mem_cons_of_mem _ hb)) hr
        simp only [List.foldr_cons, evalVals, ht, ih, List.map_cons]

/-- A relation reads a row's operand at the type of the value the row reads. -/
theorem termOf_typed {st : State σ} (hw : st.WellFormed = true) (v : SValuation) (entry now : Store)
    (history : σ.History) {x : String} (hx : st.isVal x = true) {w : Owned}
    (h : operandValue σ (evalAll σ v st) st.tyOf x = some w) :
    ReadTyped σ (frameOf σ st (evalAll σ v st) entry now history) (st.termOf x) w := by
  obtain ⟨hc, ty, hty, typed⟩ := operandValue_some h
  refine ⟨ty, typed, ?_⟩
  obtain ⟨e, he, _, het⟩ := value_entry hw v entry now history hx (contentValue_some hc)
  obtain ⟨n, hn, rfl, sv, hk⟩ := isVal_mem hx
  have hcontent := val_content hw hn hk (contentValue_some hc)
  unfold State.termOf
  rw [wf_canon hw n hn, node?_of_mem (wf_parts hw).1 hn]
  split
  · next b s z t heq =>
    have hn' := Option.some.inj heq
    rw [hn'] at hcontent
    have hw' : Held.owned (.int b s z) = .owned w := Option.some.inj hcontent
    cases hw'
    exact Or.inr ⟨b, s, z, rfl, rfl⟩
  · refine Or.inl ?_
    have hf : (frameOf σ st (evalAll σ v st) entry now history).tyOf n.name = some e.ty := by
      unfold RelFrame.tyOf
      rw [he]
      rfl
    exact hf.trans (het.symm.trans hty)

/-- So the relation a query row states reads each at its value's type. -/
theorem terms_typed {st : State σ} (hw : st.WellFormed = true) (v : SValuation) (entry now : Store)
    (history : σ.History) : ∀ (args : List String) (ws : List Owned), (∀ a ∈ args, st.isVal a = true) →
      (∀ p ∈ args.zip ws, operandValue σ (evalAll σ v st) st.tyOf p.1 = some p.2) →
      ∀ p ∈ (args.foldr (fun a acc => Terms.cons (st.termOf a) acc) .nil).toList.zip ws,
        ReadTyped σ (frameOf σ st (evalAll σ v st) entry now history) p.1 p.2
  | [], _, _, _, _, m => by cases m
  | _ :: _, [], _, _, _, m => by cases m
  | a :: args, w :: ws, hval, h, p, m => by
    have m : p ∈ (st.termOf a, w) :: (args.foldr (fun a acc => Terms.cons (st.termOf a) acc) .nil).toList.zip ws := m
    rcases List.mem_cons.1 m with rfl | m
    · exact termOf_typed hw v entry now history (hval a List.mem_cons_self)
        (h (a, w) (by rw [List.zip_cons_cons]; exact List.mem_cons_self))
    · exact terms_typed hw v entry now history args ws (fun b hb => hval b (List.mem_cons_of_mem _ hb))
        (fun q hq => h q (by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ hq)) p m

/-- The two values a comparison row reads are of one type [OP-17]. -/
theorem comparedValues_typed (laws : StateLaws σ) {st : State σ} {memo : List (String × Option Held)} {r : String}
    {op : Cmp} {a b : String} {x y : Owned} (types : st.operandTypes r [a, b] = true)
    (cmp : σ.rowCmp r = some op) (hx : operandValue σ memo st.tyOf a = some x)
    (hy : operandValue σ memo st.tyOf b = some y) : ∃ ty, σ.typed x ty = true ∧ σ.typed y ty = true := by
  obtain ⟨_, t, ht, tx⟩ := operandValue_some hx
  obtain ⟨_, u, hu, ty⟩ := operandValue_some hy
  have h := (Bool.and_eq_true_iff.1 types).2
  unfold State.comparedOperands at h
  rw [cmp] at h
  have h : ((st.tyOf a).any fun ty => (st.tyOf b).any (σ.sameTy ty)) = true := h
  rw [ht] at h
  have h : (st.tyOf b).any (σ.sameTy t) = true := h
  rw [hu] at h
  have same : t = u := laws.same_ty t u h
  exact ⟨u, same ▸ tx, ty⟩

/-- The relation a value of the truth type states has the value's truth, at
each depth to which its operands are expanded. -/
theorem statedBy_holds (laws : StateLaws σ) {st : State σ} (hw : st.WellFormed = true) (v : SValuation)
    (entry now : Store) (history : σ.History) : ∀ (n : Nat) (c : String) (b : Bool),
      st.isVal (st.canon c) = true → st.tyOf (st.canon c) = some σ.truth →
      contentIn (evalAll σ v st) (st.canon c) = some (.owned (Owned.bool b)) →
      evalRel σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now history) (st.statedBy n c) = some b := by
  have atom : ∀ (c : String) (b : Bool), st.isVal (st.canon c) = true → st.tyOf (st.canon c) = some σ.truth →
      contentIn (evalAll σ v st) (st.canon c) = some (.owned (Owned.bool b)) →
      evalRel σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now history)
        (.isV (.name (st.canon c)) false "True") = some b := by
    intro c b hval hty hc
    obtain ⟨e, he, hh, het⟩ := value_entry hw v entry now history hval hc
    rw [hty] at het
    have hv : σ.variants e.ty = some ["False", "True"] := by
      rw [← Option.some.inj het]
      exact laws.truth_variants
    rw [evalRel_isV (k := 1) rfl he hv hh (by decide)]
    cases b <;> rfl
  intro n
  induction n with
  | zero => exact fun c b hval hty hc => atom c b hval hty hc
  | succ n ih =>
    intro c b hval hty hc
    obtain ⟨nd, hn, hne, sv, hk⟩ := isVal_mem hval
    have hnode := node?_of_mem (wf_parts hw).1 hn
    rw [hne] at hnode
    have hcon := val_content hw (v := v) (h := .owned (Owned.bool b)) hn hk (by rw [hne]; exact hc)
    obtain ⟨nm, kind, ty⟩ := nd
    dsimp only at hk
    subst hk
    cases sv with
    | row r args =>
      have hargs : args.all st.isVal = true ∧ st.operandTypes r args = true := by
        have hw' := hw
        simp only [State.WellFormed, Bool.and_eq_true] at hw'
        have hk := hw'.2.1.1.1
        unfold State.nodeKinds at hk
        have h := List.all_eq_true.1 (Bool.and_eq_true_iff.1 hk).2 _ hn
        exact Bool.and_eq_true_iff.1 h
      have hvals : ∀ a ∈ args, st.isVal a = true := List.all_eq_true.1 hargs.1
      have hrow : ((args.mapM (operandValue σ (evalAll σ v st) st.tyOf)).bind (σ.apply r)).map Held.owned =
          some (.owned (Owned.bool b)) := hcon
      obtain ⟨z, hz, hzb⟩ := WinFacts.map_some hrow
      cases hzb
      obtain ⟨ws, hread, happ⟩ := Option.bind_eq_some_iff.1 hz
      obtain ⟨hws, hall⟩ := operandValues_some args ws hread
      -- An operand's relation, given its truth.
      have sub : ∀ a ∈ args, (σ.rowTruth r).isSome = true → ∀ p,
          contentValue (evalAll σ v st) a = some (Owned.bool p) →
          evalRel σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now history) (st.statedBy n a) = some p := by
        intro a ha hsome p hp
        have hcan := canon_of_has hw (has_of_isVal (hvals a ha))
        have htr : st.tyOf a = some σ.truth := by
          have h := (Bool.and_eq_true_iff.1 hargs.2).1
          unfold State.truthOperands at h
          cases ht : σ.rowTruth r with
          | none =>
            rw [ht] at hsome
            cases hsome
          | some k =>
            rw [ht] at h
            have h' := List.all_eq_true.1 (show args.all _ = true from h) a ha
            cases hta : st.tyOf a with
            | none =>
              rw [hta] at h'
              cases h'
            | some t =>
              rw [hta] at h'
              rw [laws.same_ty _ _ (show σ.sameTy σ.truth t = true from h')]
        refine ih a p ?_ ?_ ?_
        · rw [hcan]
          exact hvals a ha
        · rw [hcan]
          exact htr
        · rw [hcan]
          exact contentValue_some hp
      have term : ∀ a ∈ args, ∀ x, contentValue (evalAll σ v st) a = some x →
          evalVal σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now history) (st.termOf a) =
            some (Val.ofOwned x) := by
        intro a ha x hx
        exact termOf_value hw v entry now history (hvals a ha) hx
      have two : ∀ a a', args = [a, a'] → ∃ x y, contentValue (evalAll σ v st) a = some x ∧
          contentValue (evalAll σ v st) a' = some y ∧ ws = [x, y] := by
        intro a a' he
        rw [he] at hws
        cases hx : contentValue (evalAll σ v st) a with
        | none => simp [List.mapM_cons, hx] at hws
        | some x =>
          cases hy : contentValue (evalAll σ v st) a' with
          | none => simp [List.mapM_cons, hx, hy] at hws
          | some y => exact ⟨x, y, rfl, rfl, by simpa [List.mapM_cons, hx, hy] using hws.symm⟩
      rw [statedBy_row hnode]
      rcases rowStated_cases st r args (st.canon c) (st.statedBy n) with
        ⟨op, a, a', hcmp, he, hr⟩ | ⟨a, htr, he, hr⟩ | ⟨k, a, a', htr, he, hr⟩ | hr
      · rw [hr]
        obtain ⟨x, y, hx, hy, hxy⟩ := two a a' he
        rw [hxy] at happ
        rw [he, hxy] at hall
        obtain ⟨t, ht, hbt⟩ := laws.row_cmp r op x y _ (st.termOf a) (st.termOf a') _ hcmp happ
          (comparedValues_typed laws (by rw [← he]; exact hargs.2) hcmp (hall (a, x) (by simp)) (hall (a', y) (by simp)))
          (term a (by rw [he]; simp) x hx) (term a' (by rw [he]; simp) y hy)
        rw [ht, bool_inj hbt]
      · rw [hr]
        obtain ⟨bs, t, hbs, ht, hbt⟩ := laws.row_truth r _ ws _ htr happ
        have hx : ∃ x, contentValue (evalAll σ v st) a = some x ∧ ws = [x] := by
          rw [he] at hws
          cases hx : contentValue (evalAll σ v st) a with
          | none => simp [List.mapM_cons, hx] at hws
          | some x => exact ⟨x, rfl, by simpa [List.mapM_cons, hx] using hws.symm⟩
        obtain ⟨x, hx, hxs⟩ := hx
        rw [hxs] at hbs
        rcases bs with _ | ⟨p, _ | ⟨q, bs⟩⟩
        · simp at hbs
        · have hp : x = Owned.bool p := by simpa using hbs
          rw [hp] at hx
          have hs := sub a (by rw [he]; simp) (by rw [htr]; rfl) p hx
          have ht' : (!p) = t := Option.some.inj ht
          rw [bool_inj hbt, ← ht']
          simp only [evalRel, hs, Option.map_some]
        · simp at hbs
      · rw [hr]
        obtain ⟨bs, t, hbs, ht, hbt⟩ := laws.row_truth r _ ws _ htr happ
        obtain ⟨x, y, hx, hy, hxy⟩ := two a a' he
        rw [hxy] at hbs
        rcases bs with _ | ⟨p, _ | ⟨q, _ | ⟨q', bs⟩⟩⟩
        · simp at hbs
        · simp at hbs
        · have hpq : x = Owned.bool p ∧ y = Owned.bool q := by simpa using hbs
          rw [hpq.1] at hx
          rw [hpq.2] at hy
          have h1 := sub a (by rw [he]; simp) (by rw [htr]; rfl) p hx
          have h2 := sub a' (by rw [he]; simp) (by rw [htr]; rfl) q hy
          rw [bool_inj hbt]
          cases k with
          | bnot => cases ht
          | band | bor | bxor =>
            simp only [evalRel, h1, h2]
            exact ht
        · simp at hbs
      · rw [hr]
        split
        · rename_i hq
          obtain ⟨t, ht, hbt⟩ := laws.row_query r ws _ _ _ hq happ
            (evalVals_operands hw v entry now history args ws hvals hws)
            (terms_typed hw v entry now history args ws hvals hall)
          rw [ht, bool_inj hbt]
        · exact atom c b hval hty hc
    | _ =>
      rw [State.statedBy.eq_def]
      simp only [hnode]
      exact atom c b hval hty hc

theorem branch_covers (laws : StateLaws σ) {st : State σ} (hw : st.WellFormed = true) {a a' : ArrivalAt σ}
    {v : SValuation} {c : String} {truth : Bool} {site : String}
    (hform : (Act.branch c truth site : Act σ).formedIn st = true) (hc : CoversUnder σ st a v)
    (hact : ActTaken σ st v a a' (.branch c truth site)) :
    ∃ w, CoversUnder σ (st.perform (.branch c truth site)) a' w ∧ ActOutput st (.branch c truth site) v w := by
  obtain ⟨hcon, hty, rfl⟩ := hact
  refine ⟨v, ?_, actOutput_same v⟩
  show CoversUnder σ (st.branch c truth site) a' v
  unfold State.branch
  refine coversUnder_addFact hc fun _ => ⟨fun _ => ?_, fun h => by cases h⟩
  have hs := statedBy_holds laws hw v a'.entry a'.store a'.history st.nodes.length c truth
    (show st.isVal (st.canon c) = true from hform) hty hcon
  show evalRel σ.toRelSetting _ _ = some true
  cases truth with
  | true => exact hs
  | false =>
    show evalRel σ.toRelSetting _ (.truth1 .bnot (st.statedBy st.nodes.length c)) = some true
    simp only [evalRel, hs, Option.map_some, Bool.not_false]

/-! ## A counted binder's edge

With no referent read requested (`requests := some []`), `valuesFor` reads
each name's root and nothing else: it asks for no input of its own, so the
valuation needs no new assignment. -/

/-- A read map that asks for no referent read and gives none. -/
structure Unasked (m : ReadMap) : Prop where
  requests : m.requests = some []
  inputs : m.inputs = []
  deref : ∀ y, m.deref y = none
  entryDeref : ∀ y, m.entryDeref y = none

theorem mapSelections_unasked {st : State σ} {m : ReadMap} (h : Unasked m) (x ref : String) (t : RefTarget)
    (entry : Option (String × String)) (name : String) (activation : Bool) :
    (st.mapSelections m x ref t entry name activation).1 = st ∧
      Unasked (st.mapSelections m x ref t entry name activation).2 := by
  have both : ∀ (f : String → Option String), (∀ y, f y = none) → ∀ y, (if y == x then none else f y) = none := by
    intro f hf y
    split
    · rfl
    · exact hf y
  have hr : ∀ b, m.requested x b = some [] := fun b => by simp [ReadMap.requested, h.requests]
  unfold State.mapSelections
  split
  · cases entry with
    | none =>
      simp only [mapLeg_unused (hr false), guardRead_unread, Option.isNone_none, Bool.and_self, Bool.or_true,
        ↓reduceIte]
      exact ⟨trivial, h.requests, h.inputs, both _ h.deref, both _ h.entryDeref⟩
    | some e =>
      simp only [mapLeg_unused (hr false), mapLeg_unused (hr true), guardRead_unread, Option.isNone_none,
        Bool.and_self, Bool.or_true, ↓reduceIte]
      exact ⟨trivial, h.requests, h.inputs, both _ h.deref, both _ h.entryDeref⟩
  · exact ⟨rfl, h⟩

theorem mapAlternatives_unasked {st : State σ} {m : ReadMap} (h : Unasked m) (x ref : String)
    (ev : String → Option String) : st.mapAlternatives m x ref ev = (st, m) := by
  have hr : ∀ b, m.requested x b = some [] := fun b => by simp [ReadMap.requested, h.requests]
  unfold State.mapAlternatives
  split
  · rfl
  · split
    · rfl
    · simp [hr, h.deref, h.entryDeref]

theorem addTypeFacts_keeps (st : State σ) (site value : String) (ty : σ.Ty) :
    ∀ f ∈ st.facts, f ∈ (st.addTypeFacts site value ty).facts := by
  unfold State.addTypeFacts
  apply foldl_addFact_keeps
  intro st' a
  obtain ⟨s, i⟩ := a
  exact addFact_keeps _ _ _ _ _

theorem readVer_keeps (st : State σ) (name ver : String) (path : SPath) :
    ∀ f ∈ st.facts, f ∈ (st.readVer name ver path).facts := by
  intro f hf
  unfold State.readVer
  dsimp only
  split
  · exact hf
  · split
    · exact addTypeFacts_keeps _ _ _ _ f (by rw [alias_facts]; exact hf)
    · exact (addValue_keeps st _ _ _).2 f hf

theorem readInto_keeps (st : State σ) (name root : String) (path : SPath) :
    ∀ f ∈ st.facts, f ∈ (st.readInto name root path).facts := by
  intro f hf
  unfold State.readInto
  split
  · split
    · exact readVer_keeps st _ _ _ f hf
    · split
      · exact (addValue_keeps st _ _ _).2 f hf
      · exact hf
  · exact hf

theorem valuesFor_unasked (st : State σ) (xs : List String) (ev : String → Option String) :
    (∀ f ∈ st.facts, f ∈ (st.valuesFor xs ev (some [])).1.facts) ∧ Unasked (st.valuesFor xs ev (some [])).2 := by
  unfold State.valuesFor
  dsimp only
  refine foldl_inv (fun acc : State σ × ReadMap => (∀ f ∈ st.facts, f ∈ acc.1.facts) ∧ Unasked acc.2) _ ?_ _
    ⟨fun _ hf => hf, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  intro acc x _ h
  obtain ⟨s, m⟩ := acc
  obtain ⟨hf, hm⟩ := h
  dsimp only at hf hm ⊢
  split
  · rename_i r _
    split
    · rename_i ver _
      split
      · exact ⟨hf, hm⟩
      · have hf' : ∀ f ∈ st.facts, f ∈ (s.readInto (s.readKey ver []) r []).facts :=
          fun f h => readInto_keeps s _ _ _ f (hf f h)
        have hm' : ∀ g : String → Option String, Unasked { m with name := g } :=
          fun g => ⟨hm.requests, hm.inputs, hm.deref, hm.entryDeref⟩
        split
        · split
          · have hs := fun g => mapSelections_unasked (st := s.readInto (s.readKey ver []) r []) (hm' g)
            refine ⟨?_, (hs _ _ _ _ _ _ _).2⟩
            rw [(hs _ _ _ _ _ _ _).1]
            exact hf'
          · exact ⟨hf', hm' _⟩
        · rw [mapAlternatives_unasked (hm' _)]
          exact ⟨hf', hm' _⟩
    · exact ⟨hf, hm⟩
  · exact ⟨hf, hm⟩

theorem binder_covers (hvf : ValuesForCovered) (laws : StateLaws σ) {st : State σ} (hw : st.WellFormed = true)
    {a a' : ArrivalAt σ} {v : SValuation} {x upper : String} {inside : Bool} {site : String}
    (hform : (Act.binder x upper inside site : Act σ).formedIn st = true) (hc : CoversUnder σ st a v)
    (hact : ActTaken σ st v a a' (.binder x upper inside site)) :
    ∃ w, CoversUnder σ (st.perform (.binder x upper inside site)) a' w ∧
      ActOutput st (.binder x upper inside site) v w := by
  obtain ⟨rfl, hheld, hf⟩ := hact
  refine ⟨v, ?_, actOutput_same v⟩
  have hb : st.bindingsApart [x, upper] = true := (Bool.and_eq_true_iff.1 hform).2
  have hcov := hvf σ st [x, upper] (fun _ => none) [] a' v laws hw hb (fun _ _ h => by cases h)
    (fun _ h => by cases h) hc hheld (by simp [ReadSources])
  obtain ⟨hkeep, hun⟩ := valuesFor_unasked st [x, upper] fun _ => none
  have hadd : AddsFacts (fun f => f.source = .header) (st.valuesFor [x, upper] (fun _ => none) (some [])).1
      (st.perform (.binder x upper inside site)) := by
    show AddsFacts _ _ (st.binderEdge x upper inside site)
    unfold State.binderEdge
    dsimp only
    split
    · exact AddsFacts.addFact _ _ _ _ _ _ rfl
    · exact AddsFacts.refl _
  have hcovT : CoversUnder σ (st.valuesFor [x, upper] (fun _ => none) (some [])).1 a' v := by
    generalize st.valuesFor [x, upper] (fun _ => none) (some []) = T at hcov hun ⊢
    obtain ⟨t, m⟩ := T
    refine (hcov ?_).1
    intro y h hl
    unfold ReadMap.batch at hl
    rw [show m.inputs = [] from hun.inputs] at hl
    cases hl
  refine hadd.covers hcovT fun f hm hall hsrc _ => ⟨fun _ => ?_, fun ht => by rw [hsrc] at ht; cases ht⟩
  rw [← frameOf_of_nodes v hadd.nodes]
  exact hf f hm (List.all_eq_true.2 fun g hg => List.all_eq_true.1 hall g (hkeep g hg))

/-! ## An act that places a new root -/

theorem ne_of_rootVer_none {root : String} : ∀ (l : List (String × String)), l.lookup root = none →
    ∀ r ∈ l, r.1 ≠ root
  | [], _, r, hr => by cases hr
  | (k, b) :: l, h, r, hr => by
    rw [List.lookup_cons] at h
    cases hk : root == k with
    | true =>
      rw [hk] at h
      cases h
    | false =>
      rw [hk] at h
      rcases List.mem_cons.1 hr with rfl | hr
      · have hne : root ≠ k := by simpa using hk
        exact fun he => hne he.symm
      · exact ne_of_rootVer_none l h r hr

theorem read_madeByTransfer (ver : String) (p : SPath) : State.madeByTransfer (versionReadName ver p) = true := by
  have hs : (versionReadName ver p).startsWith "v " = true := by
    unfold versionReadName
    rw [String.startsWith_string_iff, String.toList_append, String.toList_append, List.append_assoc]
    exact ⟨_, rfl⟩
  unfold State.madeByTransfer
  rw [hs]
  simp

theorem read_ne_entry (ver : String) (p : SPath) (x : String) : versionReadName ver p ≠ entryVerName x := by
  intro he
  have h := congrArg String.toList he
  unfold versionReadName entryVerName at h
  rw [String.toList_append, String.toList_append, String.toList_append,
    show "v ".toList = ['v', ' '] by decide, show "entry ".toList = ['e', 'n', 't', 'r', 'y', ' '] by decide] at h
  exact absurd (List.cons.inj h).1 (by decide)

theorem typed_of_storeTyped {st : State σ} {a : ArrivalAt σ} (hs : StoreTyped σ st a) {r ver : String}
    (hm : (r, ver) ∈ st.roots) (hf : st.formal? r = none) {p : Place} (hp : a.place r = some p) {h : Held}
    {ty : σ.Ty} (hg : a.store.get? p = some h) (ht : st.tyOf ver = some ty) : typedHeld σ h ty = true := by
  have h' := List.all_eq_true.1 (show st.roots.all _ = true from hs) (r, ver) hm
  simp only [hf, hp, Option.bind_some, hg, Option.all_some, ht, Option.any_some, Bool.and_eq_true] at h'
  exact h'.2

theorem has_new {st st' : State σ} (hnew : ∀ n ∈ st'.nodes, n ∈ st.nodes ∨ ∀ x, n.name ≠ entryVerName x)
    {x : String} (h : st.has (entryVerName x) = false) : st'.has (entryVerName x) = false := by
  cases hh : st'.has (entryVerName x) with
  | false => rfl
  | true =>
    obtain ⟨n, hn, hne⟩ := node_of_has hh
    rcases hnew n hn with hm | hm
    · rw [← hne, has_of_mem hm] at h
      cases h
    · exact absurd hne (hm x)

/-- An act that gives the state a new root, `root`, at the place `p`, whose
version `ver` has the content the store holds there, keeps the arrival
covered, where the store keeps what the state read. -/
theorem covers_placed {st st' : State σ} (hw : st.WellFormed = true) (hw' : st'.WellFormed = true)
    {a a' : ArrivalAt σ} {v : SValuation} {root ver : String} {p : Place} (hc : CoversUnder σ st a v)
    (hno : st.rootVer root = none) (hent : a'.entry = a.entry) (htook : a'.took = a.took)
    (hplace : ∀ r, r ≠ root → a'.place r = a.place r) (hconst : ConstantsKept σ.toRelSetting a.store a'.store)
    (hreads : ReadsKept st (evalAll σ v st) a a' (fun _ => false))
    (hsub : ∀ n ∈ st.nodes, n ∈ st'.nodes)
    (hnew : ∀ n ∈ st'.nodes, n ∈ st.nodes ∨ ∀ x, n.name ≠ entryVerName x)
    (hoff : ∀ n ∈ st'.nodes, root ∉ n.placeRoots)
    (hroots : st'.roots = (root, ver) :: st.roots.filter (·.1 != root)) (hjoins : st'.joins = st.joins)
    (hform : ∀ r, r ≠ root → st'.formal? r = st.formal? r) (hformR : st'.formal? root = none)
    (hp : a'.place root = some p) (hcontent : a'.store.get? p = contentIn (evalAll σ v st') ver)
    (htyped : StoreTyped σ st' a') (hentry : st'.has (entryVerName root) = false)
    (hfacts : ∀ f ∈ st'.facts, f ∈ st.facts ∨ FactTrue st' a' v f) :
    ∃ w, CoversUnder σ st' a' w ∧ KeepsInputs st v w ∧ evalAll σ w st' = evalAll σ v st' := by
  have hg : ∀ r, r ≠ root → a'.place r = v.place r := fun r hr => by rw [hplace r hr, hc.2.1]
  have hev := evalAll_place_fresh v a'.place hg st fun n hn => hoff n (hsub n hn)
  have hev' := evalAll_place_fresh v a'.place hg st' hoff
  refine ⟨{ v with place := a'.place }, ?_, fun n _ => by rw [hev], hev'⟩
  have hcov : CoversUnder σ st a' { v with place := a'.place } :=
    coversExcept_none (storeChange σ st a a' v { v with place := a'.place } (fun _ => false) hw hc rfl rfl hev
      hent htook (fun r hr => hplace r.1 (ne_of_rootVer_none st.roots hno r hr)) hconst hreads)
  have hentryOld : ∀ x, st'.has (entryVerName x) = true → st.has (entryVerName x) = true := by
    intro x hh
    cases h0 : st.has (entryVerName x) with
    | true => rfl
    | false =>
      rw [has_new hnew h0] at hh
      cases hh
  refine coversUnder_grow hw hw' hsub hjoins ?_ ?_ hcov
  · intro r hr
    rw [hroots] at hr
    rcases List.mem_cons.1 hr with rfl | hr
    · refine ⟨p, hp, ?_⟩
      unfold RootAgreement
      simp only [hformR]
      refine ⟨by rw [hev']; exact hcontent, fun h ty hg ht => ?_, fun hh => ?_⟩
      · exact typed_of_storeTyped htyped (by rw [hroots]; exact List.mem_cons_self) hformR hp hg ht
      · rw [hentry] at hh
        cases hh
    · obtain ⟨hold, hne⟩ := List.mem_filter.1 hr
      obtain ⟨q, hq, hag⟩ := hcov.2.2.2.1 r hold
      exact ⟨q, hq, rootAgreement_grow _ hw hw' hsub hentryOld (hform r.1 (by simpa using hne)) hold hag⟩
  · intro f hf
    rcases hfacts f hf with hold | hn
    · exact Or.inl hold
    · refine Or.inr ?_
      unfold FactTrue NewFactHolds at hn ⊢
      rw [hev']
      exact hn

/-! ## A binding's coming to exist -/

/-- The parts of a fresh placement's formation. -/
theorem placementFresh_parts {st : State σ} {root : String} (h : st.placementFresh root = true) :
    st.rootVer root = none ∧ st.has (entryVerName root) = false ∧ ∀ n ∈ st.nodes, root ∉ n.placeRoots := by
  unfold State.placementFresh at h
  simp only [Bool.and_eq_true] at h
  refine ⟨Option.isNone_iff_eq_none.1 h.1.1, by simpa using h.1.2, fun n hn => ?_⟩
  have h' := List.all_eq_true.1 h.2 n hn
  intro hm
  have targets : ∀ ts : List RefTarget, ts.all (·.root != root) = true → root ∉ ts.map (·.root) := by
    intro ts hts hmem
    obtain ⟨t, ht, he⟩ := List.mem_map.1 hmem
    have hne := List.all_eq_true.1 hts t ht
    simp [he] at hne
  have source : ∀ r : String, (r != root) = true → root ∉ [r] := by
    intro r hr hmem
    simp [List.mem_singleton.1 hmem] at hr
  have operands : ∀ ts : List TableTarget, ts.all (·.src.root != root) = true → root ∉ ts.map (·.src.root) := by
    intro ts hts hmem
    obtain ⟨t, ht, he⟩ := List.mem_map.1 hmem
    have hne := List.all_eq_true.1 hts t ht
    simp [he] at hne
  obtain ⟨nm, kind, ty⟩ := n
  cases kind with
  | val sv =>
    cases sv with
    | summary ts => exact targets ts h' hm
    | ref ts => exact targets ts h' hm
    | refRead reads _ =>
      obtain ⟨r, hr, hs⟩ := List.mem_flatMap.1 hm
      have h := List.all_eq_true.1 h' r hr
      cases hsrc : r.source with
      | none => simp [hsrc] at hs
      | some src =>
        rw [hsrc] at h hs
        exact source src.root h hs
    | slot _ src _ => exact source src.root h' hm
    | projection _ src => exact source src.root h' hm
    | handed call => exact operands call.targets h' hm
    | _ => cases hm
  | ver vr =>
    cases vr with
    | slots _ src _ _ => exact source src.root h' hm
    | region _ _ src _ => exact source src.root h' hm
    | stored _ call _ t =>
      obtain ⟨ht, hts⟩ := Bool.and_eq_true_iff.1 h'
      rcases List.mem_cons.1 hm with he | hm
      · exact source t.src.root ht (List.mem_singleton.2 he)
      · exact operands call.targets hts hm
    | _ => cases hm

/-- What the state has after a declaration, and what it had before. -/
theorem declare_state {st : State σ} {x root y ver : String}
    (hform : (Act.declare x root y ver : Act σ).formedIn st = true) :
    ∃ ty, st.tyOf (st.canon y) = some ty ∧
      (st.perform (.declare x root y ver)).nodes = { name := ver, kind := .ver (.value (st.canon y)), ty } :: st.nodes ∧
      (st.perform (.declare x root y ver)).roots = (root, ver) :: st.roots.filter (·.1 != root) ∧
      (st.perform (.declare x root y ver)).joins = st.joins ∧ (st.perform (.declare x root y ver)).facts = st.facts ∧
      (st.perform (.declare x root y ver)).known = st.known ∧
      (st.perform (.declare x root y ver)).names = (x, root) :: st.names := by
  have hform' : (st.fresh ver && st.placementFresh root && st.readsVal y) = true := hform
  simp only [Bool.and_eq_true] at hform'
  obtain ⟨⟨hver, _⟩, hy⟩ := hform'
  obtain ⟨m, hm, hmn, _⟩ := isVal_mem (show st.isVal (st.canon y) = true from hy)
  obtain ⟨ty, hty⟩ := tyOf_of_node ⟨m, hm, hmn⟩
  have hst : st.perform (.declare x root y ver) =
      { (st.addNode ver (.ver (.value (st.canon y))) ty).setRoot root ver with names := (x, root) :: st.names } := by
    show st.declare x root y ver = _
    simp only [State.declare, hty]
  refine ⟨ty, hty, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hst]
  · exact addNode_nodes st ver _ ty (fresh_parts hver).1
  · show (root, ver) :: (st.addNode ver _ ty).roots.filter (·.1 != root) = _
    rw [addNode_roots]
  · exact addNode_joins st ver _ ty
  · exact addNode_facts st ver _ ty
  · exact addNode_known st ver _ ty

/-- A declaration leaves which other roots are referents of reference
parameters. -/
theorem declared_formal? {st S : State σ} {x root r : String} (known : S.known = st.known)
    (names : S.names = (x, root) :: st.names) (hr : r ≠ root) : S.formal? r = st.formal? r := by
  rw [formal?_eq, formal?_eq, known, names, List.any_cons]
  have hne : (root == r) = false := by simpa using fun he : root = r => hr he.symm
  show (if ((root == r) || _) = true then _ else _) = _
  rw [hne, Bool.false_or]

theorem declare_covers (hx : TransfersExtend) (laws : StateLaws σ) {st : State σ} (hw : st.WellFormed = true)
    {a a' : ArrivalAt σ} {v : SValuation} {x root y ver : String}
    (hform : (Act.declare x root y ver : Act σ).formedIn st = true) (hc : CoversUnder σ st a v)
    (hact : ActTaken σ st v a a' (.declare x root y ver)) :
    ∃ w, CoversUnder σ (st.perform (.declare x root y ver)) a' w ∧ ActOutput st (.declare x root y ver) v w := by
  have hw' := ((hx σ (fun _ _ => false) laws).2.1 st _ hw hform).2
  obtain ⟨p, hp, hput, hent, htook, hplace, hconst, hfresh, htyped, _⟩ := hact
  have hform' : (st.fresh ver && st.placementFresh root && st.readsVal y) = true := hform
  simp only [Bool.and_eq_true] at hform'
  obtain ⟨⟨hver, hpl⟩, hy⟩ := hform'
  obtain ⟨hno, hnoEntry, hoff⟩ := placementFresh_parts hpl
  have hyv : st.isVal (st.canon y) = true := hy
  obtain ⟨m, hm, hmn, _⟩ := isVal_mem hyv
  obtain ⟨ty, _, hnodes, hroots, hjoins, hfacts, hknown, hnames⟩ := declare_state hform
  have hsub : ∀ n ∈ st.nodes, n ∈ (st.perform (.declare x root y ver)).nodes := fun n hn => by
    rw [hnodes]
    exact List.mem_cons_of_mem _ hn
  have hnew : ∀ n ∈ (st.perform (.declare x root y ver)).nodes,
      n ∈ st.nodes ∨ ∀ x, n.name ≠ entryVerName x := by
    intro n hn
    rw [hnodes] at hn
    rcases List.mem_cons.1 hn with rfl | hn
    · exact Or.inr (fresh_ne_entry hver)
    · exact Or.inl hn
  have hcontent : a'.store.get? p = contentIn (evalAll σ v (st.perform (.declare x root y ver))) ver := by
    obtain ⟨hnr', hro', _, _⟩ := wf_parts hw'
    have hmem : ({ name := ver, kind := .ver (.value (st.canon y)), ty } : SNode σ) ∈
        (st.perform (.declare x root y ver)).nodes := by
      rw [hnodes]
      exact List.mem_cons_self
    have h1 : contentIn (evalAll σ v (st.perform (.declare x root y ver))) ver =
        contentIn (evalAll σ v (st.perform (.declare x root y ver))) (st.canon y) :=
      fold_content v _ _ hnr' hro' _ hmem
    rw [get?_put_self hput, h1, ← hmn]
    exact (content_sub v hw hw' hsub m hm).symm
  obtain ⟨w, hcw, hkw, hew⟩ := covers_placed hw hw' hc hno hent htook hplace hconst
    (readsKept_fresh hc hfresh hput _) hsub hnew
    (by
      intro n hn
      rw [hnodes] at hn
      rcases List.mem_cons.1 hn with rfl | hn
      · exact List.not_mem_nil
      · exact hoff n hn)
    hroots hjoins
    (fun r hr => declared_formal? hknown hnames hr)
    (by rw [formal?_eq, hnames]; simp)
    hp hcontent htyped (has_new hnew hnoEntry)
    (fun f hf => Or.inl (by rw [← hfacts]; exact hf))
  exact ⟨w, hcw, hkw, fun _ _ => by rw [hew]⟩

/-! ## The entry of an atomic statement's block -/

/-- The whole read of a version no older node reads makes one value, with
its type's facts. -/
theorem readInto_new {st : State σ} {root ver name : String} {ty : σ.Ty} {k : Ver}
    (hroot : st.rootVer root = some ver) (hf : st.formal? root = none)
    (hver : st.node? ver = some ⟨ver, .ver k, ty⟩) (hk : ∀ x, k ≠ .value x)
    (hnone : ∀ n ∈ st.nodes, ver ∉ n.reads) (hname : st.has name = false) :
    st.readInto name root [] =
      (st.addNode name (.val (.read ver [])) ty).addTypeFacts name name ty := by
  have hproj : st.projectionOf root = none := by
    unfold State.projectionOf
    rw [hf]
    rfl
  have hty : st.tyOf ver = some ty := by
    unfold State.tyOf
    rw [hver]
    rfl
  have hpath : SPath.canonical [] st.canon = [] := rfl
  have hadd : st.addValue name (.read ver []) ty =
      (st.addNode name (.val (.read ver [])) ty).addTypeFacts name name ty := by
    unfold State.addValue
    rw [hname]
    rfl
  unfold State.readInto
  simp only [hroot, hproj]
  rw [Growing.readVer_eq]
  simp only [hpath, hty, Option.bind_some, pathTy]
  rw [Growing.olderRead_whole]
  unfold State.olderAt
  simp only [hver]
  rw [← hadd]
  split
  · rename_i x hx
    exfalso
    have hwhole : ∀ (o : Option String), (match k with | .value _ => o | _ => none) = none := by
      intro o
      cases k with
      | value x => exact absurd rfl (hk x)
      | _ => rfl
    have hx' : ∃ m ∈ st.nodes, ver ∈ m.reads := by
      cases k with
      | value z => exact absurd rfl (hk z)
      | _ =>
        have hfind : Option.map (·.name) (st.nodes.find? _) = some x := hx
        obtain ⟨m, hm, _⟩ := WinFacts.map_some hfind
        have hp := List.find?_some hm
        refine ⟨m, List.mem_of_find?_eq_some hm, ?_⟩
        obtain ⟨nm, kind, mty⟩ := m
        cases kind with
        | ver _ => cases hp
        | val sv =>
          cases sv with
          | read u q =>
            have hp' : (u == ver && q == [] && σ.sameTy ty mty) = true := hp
            simp only [Bool.and_eq_true, beq_iff_eq] at hp'
            rw [← hp'.1.1]
            exact List.mem_cons_self
          | _ => cases hp
    obtain ⟨m, hm, hr⟩ := hx'
    exact hnone m hm hr
  · rfl

/-- The first read of the freshly installed atomic version cannot reuse
an older node. Expose its exact shape before adding the carried clauses. -/
theorem atomic_read_new {st : State σ} (hw : st.WellFormed = true)
    {root ver : String} {ty : σ.Ty}
    (hver : st.fresh ver = true) (hreadNew : st.has (versionReadName ver []) = false) :
    let s1 := { (st.addNode ver (.ver .base) ty).setRoot root ver with
      known := (st.addNode ver (.ver .base) ty).known.filter (·.1 != root) }
    let x := versionReadName ver []
    s1.nodes = { name := ver, kind := .ver .base, ty } :: st.nodes ∧
    s1.has x = false ∧ s1.formal? root = none ∧
    s1.readInto x root [] = (s1.addNode x (.val (.read ver [])) ty).addTypeFacts x x ty := by
  have hhas := (fresh_parts hver).1
  have hneRead : versionReadName ver [] ≠ ver := by
    intro he
    have hm := read_madeByTransfer ver []
    rw [he] at hm
    unfold State.fresh at hver
    rw [hm] at hver
    simp at hver
  let s1 : State σ := { (st.addNode ver (.ver .base) ty).setRoot root ver with
    known := (st.addNode ver (.ver .base) ty).known.filter (·.1 != root) }
  let s0 : State σ := s1.addNode (versionReadName ver []) (.val (.read ver [])) ty
  have hs1node : ∀ y, s1.node? y = (st.addNode ver (.ver .base) ty).node? y := fun _ => rfl
  have hs1nodes : s1.nodes = { name := ver, kind := .ver .base, ty } :: st.nodes :=
    addNode_nodes st ver _ ty hhas
  have hs1has : s1.has (versionReadName ver []) = false := by
    unfold State.has
    rw [hs1node, addNode_node?_ne st ver _ ty hneRead]
    exact hreadNew
  have hs1form : s1.formal? root = none := by
    rw [formal?_eq]
    split
    · rfl
    · cases hl : s1.known.lookup root with
      | none => rfl
      | some d =>
        have hmem := mem_of_lookup _ hl
        have hb := (List.mem_filter.1 (show (root, d) ∈ List.filter (·.1 != root) _ from hmem)).2
        simp at hb
  have hsub1 : ∀ n ∈ s1.nodes, ver ∉ n.reads := by
    intro n hn hr
    rw [hs1nodes] at hn
    rcases List.mem_cons.1 hn with rfl | hn
    · cases hr
    · obtain ⟨m, hm, hmn⟩ := readsOlder_mem st.nodes (wf_parts hw).2.1 n hn ver hr
      have hh := has_of_mem hm
      rw [hmn, hhas] at hh
      cases hh
  have hreadInto := readInto_new (st := s1) (root := root) (ver := ver) (name := versionReadName ver []) (ty := ty)
    (k := .base) (setRoot_rootVer_self _ root ver) hs1form
    (by rw [hs1node]; exact addNode_node?_self st ver _ ty hhas) (fun _ h => by cases h) hsub1 hs1has
  exact ⟨hs1nodes, hs1has, hs1form, hreadInto⟩

/-- The new facts at atomic entry come from the type of the whole read
or from an invariant carried by that type. Keep the source clause for
the proof that the opening act can be taken. -/
def AtomicFact (σ : StateSetting) (ty : σ.Ty) (read : String) (f : Fact) : Prop :=
  (f.source = .type ∧ f.stated ∈ typeFacts σ read ty) ∨
  (f.source = .atomic ∧ ∃ c ∈ σ.carries ty, State.atomicInvariant? σ ty read c = some f.stated)

structure AtomicShape (st t : State σ) (root ver : String) (ty : σ.Ty) : Prop where
  nodes : t.nodes = { name := versionReadName ver [], kind := .val (.read ver []), ty } ::
    { name := ver, kind := .ver .base, ty } :: st.nodes
  roots : t.roots = (root, ver) :: st.roots.filter (·.1 != root)
  joins : t.joins = st.joins
  names : t.names = st.names
  known : t.known = st.known.filter (·.1 != root)
  own : t.formal? root = none
  facts : ∀ f ∈ t.facts, f ∈ st.facts ∨
    (st.facts.all (·.id != f.id) = true ∧ AtomicFact σ ty (versionReadName ver []) f)

theorem atomic_shape {st : State σ} (hw : st.WellFormed = true)
    {root ver : String} {ty : σ.Ty} {site : String}
    (hform : (Act.atomic root ver ty site : Act σ).formedIn st = true) :
    AtomicShape st (st.perform (.atomic root ver ty site)) root ver ty := by
  have hform' : (st.fresh ver && st.placementFresh root && !st.has (versionReadName ver []) &&
      (st.aliases.lookup (versionReadName ver [])).isNone &&
      (σ.carries ty).all fun c => (State.atomicInvariant? σ ty (versionReadName ver []) c).isSome) = true := hform
  simp only [Bool.and_eq_true] at hform'
  obtain ⟨⟨⟨⟨hver, _⟩, hread⟩, noAlias⟩, _⟩ := hform'
  have hreadNew : st.has (versionReadName ver []) = false := by simpa using hread
  let s1 : State σ := { (st.addNode ver (.ver .base) ty).setRoot root ver with
    known := (st.addNode ver (.ver .base) ty).known.filter (·.1 != root) }
  let s0 : State σ := s1.addNode (versionReadName ver []) (.val (.read ver [])) ty
  obtain ⟨hs1nodes, hs1has, hs1form, hreadInto⟩ :=
    atomic_read_new (root := root) (ty := ty) hw hver hreadNew
  let P := AtomicFact σ ty (versionReadName ver [])
  have hadd : AddsFacts P s0 (st.perform (.atomic root ver ty site)) := by
    show AddsFacts P s0 (st.atomicEntry root ver ty site)
    unfold State.atomicEntry
    dsimp only
    have htypes : AddsFacts P s0 (s1.readInto (versionReadName ver []) root []) := by
      rw [hreadInto]
      unfold State.addTypeFacts
      apply AddsFacts.foldl
      intro s x hxm
      obtain ⟨t, i⟩ := x
      exact AddsFacts.addFact s _ _ _ _ _ (.inl ⟨rfl, mem_of_mem_zipIdx hxm⟩)
    have canon : (s1.readInto (versionReadName ver []) root []).canon (versionReadName ver []) =
        versionReadName ver [] := by
      obtain ⟨fs, eq⟩ := htypes.shape
      rw [eq, State.canon]
      change (s0.aliases.lookup (versionReadName ver [])).getD (versionReadName ver []) = versionReadName ver []
      rw [show s0.aliases = s1.aliases from addNode_aliases s1 (versionReadName ver []) (.val (.read ver [])) ty,
        show s1.aliases = st.aliases from addNode_aliases st ver (.ver .base) ty, Option.isNone_iff_eq_none.mp noAlias]
      rfl
    refine htypes.trans (AddsFacts.foldl _ _ ?_ _)
    intro s x mem
    obtain ⟨c, i⟩ := x
    dsimp only
    split
    · rename_i body found
      have same := congrArg (fun name => State.atomicInvariant? σ ty name c) canon.symm
      exact AddsFacts.addRead s _ _ _ _ _ (.inr ⟨rfl, c, mem_of_mem_zipIdx mem, same.trans found⟩)
    · exact AddsFacts.refl s
  have hs0nodes : s0.nodes = { name := versionReadName ver [], kind := .val (.read ver []), ty } ::
      { name := ver, kind := .ver .base, ty } :: st.nodes := by
    rw [← hs1nodes]
    exact addNode_nodes s1 _ _ ty hs1has
  have hnodes := hadd.nodes.trans hs0nodes
  have hs0facts : s0.facts = st.facts := (addNode_facts s1 _ _ ty).trans (addNode_facts st ver _ ty)
  have hshape : (st.perform (.atomic root ver ty site)).roots = (root, ver) :: st.roots.filter (·.1 != root) ∧
      (st.perform (.atomic root ver ty site)).joins = st.joins ∧
      (st.perform (.atomic root ver ty site)).names = st.names ∧
      (st.perform (.atomic root ver ty site)).known = st.known.filter (·.1 != root) := by
    obtain ⟨fs, hfs⟩ := hadd.shape
    rw [hfs]
    refine ⟨?_, ?_, ?_, ?_⟩
    · show s0.roots = _
      rw [show s0.roots = s1.roots from addNode_roots s1 _ _ ty]
      show (root, ver) :: (st.addNode ver _ ty).roots.filter (·.1 != root) = _
      rw [addNode_roots]
    · show s0.joins = _
      rw [show s0.joins = s1.joins from addNode_joins s1 _ _ ty]
      exact addNode_joins st ver _ ty
    · show s0.names = _
      rw [show s0.names = s1.names from addNode_names s1 _ _ ty]
      exact addNode_names st ver _ ty
    · show s0.known = _
      rw [show s0.known = s1.known from addNode_known s1 _ _ ty]
      show (st.addNode ver _ ty).known.filter (·.1 != root) = _
      rw [addNode_known]
  obtain ⟨hroots, hjoins, hnames, hknown⟩ := hshape
  refine ⟨hnodes, hroots, hjoins, hnames, hknown, ?_, ?_⟩
  · have hs0 : s0.formal? root = none := by
      rw [formal?_eq, show s0.known = s1.known from addNode_known s1 _ _ ty,
        show s0.names = s1.names from addNode_names s1 _ _ ty, ← formal?_eq]
      exact hs1form
    obtain ⟨fs, hfs⟩ := hadd.shape
    rw [hfs]
    exact hs0
  · intro f hf
    have fact := hadd.new f hf
    rw [hs0facts] at fact
    exact fact

theorem atomic_covers (hx : TransfersExtend) (laws : StateLaws σ) {st : State σ} (hw : st.WellFormed = true)
    {a a' : ArrivalAt σ} {v : SValuation} {root ver : String} {ty : σ.Ty} {site : String}
    (hform : (Act.atomic root ver ty site : Act σ).formedIn st = true) (hc : CoversUnder σ st a v)
    (hact : ActTaken σ st v a a' (.atomic root ver ty site)) :
    ∃ w, CoversUnder σ (st.perform (.atomic root ver ty site)) a' w ∧
      ActOutput st (.atomic root ver ty site) v w := by
  have hw' := ((hx σ (fun _ _ => false) laws).2.1 st _ hw hform).2
  obtain ⟨p, ⟨hp, _, happart⟩, hcontent, hent, htook, hplace, hstore, hconst, htaken, htyped, hhold, _⟩ := hact
  have hform' : (st.fresh ver && st.placementFresh root && !st.has (versionReadName ver []) &&
      (st.aliases.lookup (versionReadName ver [])).isNone &&
      (σ.carries ty).all fun c => (State.atomicInvariant? σ ty (versionReadName ver []) c).isSome) = true := hform
  simp only [Bool.and_eq_true] at hform'
  obtain ⟨⟨⟨⟨hver, hpl⟩, hread⟩, _⟩, _⟩ := hform'
  obtain ⟨hno, hnoEntry, hoff⟩ := placementFresh_parts hpl
  have hreadNew : st.has (versionReadName ver []) = false := by simpa using hread
  obtain ⟨hnodes, hroots, hjoins, hnames, hknown, own, facts⟩ := atomic_shape hw hform
  have hsub : ∀ n ∈ st.nodes, n ∈ (st.perform (.atomic root ver ty site)).nodes := fun n hn => by
    rw [hnodes]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hn)
  have hnew : ∀ n ∈ (st.perform (.atomic root ver ty site)).nodes,
      n ∈ st.nodes ∨ ∀ x, n.name ≠ entryVerName x := by
    intro n hn
    rw [hnodes] at hn
    rcases List.mem_cons.1 hn with rfl | hn
    · exact Or.inr (read_ne_entry ver [])
    · rcases List.mem_cons.1 hn with rfl | hn
      · exact Or.inr (fresh_ne_entry hver)
      · exact Or.inl hn
  obtain ⟨w, hcw, hkw, hew⟩ := covers_placed hw hw' hc hno hent htook hplace hconst
    (happart.elim (fun off => readsKept_storeRoot hc off hstore _) fun still => readsKept_root hc still hstore _)
    hsub hnew
    (by
      intro n hn
      rw [hnodes] at hn
      rcases List.mem_cons.1 hn with rfl | hn
      · exact List.not_mem_nil
      · rcases List.mem_cons.1 hn with rfl | hn
        · exact List.not_mem_nil
        · exact hoff n hn)
    hroots hjoins
    (by
      intro r hr
      rw [formal?_eq, formal?_eq, hknown, hnames, lookup_filter_ne root r hr])
    own hp hcontent htyped (has_new hnew hnoEntry)
    (by
      intro f hf
      rcases facts f hf with hold | ⟨hall, hP⟩
      · exact Or.inl hold
      · refine Or.inr ?_
        intro _
        refine ⟨fun _ => hhold f hf hall, fun hsrc y hy _ => ?_⟩
        rcases hP with ⟨_, typed⟩ | ⟨atomic, _⟩
        · rw [typeFacts_names typed y hy]
          refine (htaken { name := versionReadName ver [], kind := .val (.read ver []), ty } ?_ hreadNew).1
          rw [hnodes]
          exact List.mem_cons_self
        · rw [atomic] at hsrc
          cases hsrc)
  exact ⟨w, hcw, hkw, fun _ _ => by rw [hew]⟩

/-! ## The edge acts -/

/-- `EdgeActsCovered`, where each transfer extends its state
(`TransfersExtend`) and the reads `valuesFor` makes keep an arrival covered
(`ValuesForCovered`). -/
theorem edgeActsCovered_of (hx : TransfersExtend) (hvf : ValuesForCovered) : EdgeActsCovered := by
  intro σ st a a' v act laws hw hform hc hcase hact
  rcases hcase with ⟨x, root, y, ver, rfl⟩ | ⟨c, t, site, rfl⟩ | ⟨s, arms, k, site, rfl⟩ |
    ⟨x, u, inside, site, rfl⟩ | ⟨root, ver, ty, site, rfl⟩ | ⟨root, rfl⟩
  · exact declare_covers hx laws hw hform hc hact
  · exact branch_covers laws hw hform hc hact
  · exact arm_covers hc hact
  · exact binder_covers hvf laws hw hform hc hact
  · exact atomic_covers hx laws hw hform hc hact
  · exact leave_covers hw hc hact

end StateProof

/-- A change of the store that keeps what a state's roots read keeps the
arrival covered, but for the roots left out. -/
theorem storeChangeKeepsCovered : StoreChangeKeepsCovered := StateProof.storeChange

end Kernel
