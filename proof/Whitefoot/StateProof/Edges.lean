import Whitefoot.StateProof.Basics
import Whitefoot.StateProof.Call
import Whitefoot.CoverCheck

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
- `coversUnder_grow` takes the coverage of a state to a larger one whose
  further roots agree with the store and whose further facts hold.
-/

namespace Kernel
namespace StateProof

variable {σ : StateSetting}

/-! ## The frame of a store change -/

/-- With no root left out, `CoversExcept` is `CoversUnder`. -/
theorem coversExcept_none {st : State σ} {a : ArrivalAt σ} {v : SValuation}
    (h : CoversExcept σ st a v (fun _ => false)) : CoversUnder σ st a v :=
  ⟨h.1, h.2.1, h.2.2.1, fun r hr => h.2.2.2.1 r hr rfl, h.2.2.2.2⟩

/-- A formal referent's agreement reads the current store only through its
observations. -/
theorem formalAgreement_store {st : State σ} {d : FormalReads} {memo : List (String × Option Held)}
    {entry now now' : Store} {root ver : String} {p : Place}
    (hk : ∀ h ty, contentIn memo d.capture = some h → st.tyOf (entryVerName root) = some ty →
      observed st d memo entry ty (captureContents now' h) = observed st d memo entry ty (captureContents now h))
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
        rw [hk c ty hc ht]
        exact h

/-- A root's agreement with the stores reads the current store only where
`ReadsKept` compares it. -/
theorem rootAgreement_store {st : State σ} {memo : List (String × Option Held)} {entry now now' : Store}
    {root ver : String} {p : Place}
    (hk : match st.formal? root with
      | none => now'.get? p = now.get? p
      | some d => ∀ h ty, contentIn memo d.capture = some h → st.tyOf (entryVerName root) = some ty →
          observed st d memo entry ty (captureContents now' h) =
            observed st d memo entry ty (captureContents now h))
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
    have hb : p = b := ht.1.1.2
    subst hb
    have hall : ∀ q ∈ es, p.covers q = true := by
      have hel := ht.2
      cases he : σ.element ty with
      | none =>
        rw [he] at hel
        cases hel
      | some el =>
        rw [he] at hel
        intro q hq
        have h := List.all_eq_true.1 (show es.all (fun q => p.covers q &&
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

/-! ## A put and the shape above it -/

/-- A put of a part keeps an aggregate at each place strictly above it. -/
theorem setAt_above : ∀ (q : Path) (i : Nat) (rest : Path) (w w' : Owned) (x : Option Owned),
    w.setAt (q ++ i :: rest) x = some w' →
      ∃ a b, w.at? q = some a ∧ w'.at? q = some b ∧ a.setAt (i :: rest) x = some b
  | [], i, rest, w, w', x, h => ⟨w, w', by simp [Owned.at?], by simp [Owned.at?], h⟩
  | k :: q, i, rest, w, w', x, h => by
    cases w
    case agg hp tg ps =>
      have hne : (q ++ i :: rest).isEmpty = false := by cases q <;> rfl
      simp only [List.cons_append, Owned.setAt, hne, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      next child hchild =>
        split at h
        next changed hchanged =>
          obtain ⟨ps', hps, rfl⟩ := WinFacts.map_some h
          obtain ⟨a, b, h1, h2, h3⟩ := setAt_above q i rest child changed x hchanged
          have hnew := WinFacts.get?_set?_self ps k (some changed) ps' hps
          exact ⟨a, b, by simp only [Owned.at?, hchild, h1], by simp only [Owned.at?, hnew, h2], h3⟩
        next => cases h
      next => cases h
    all_goals simp [Owned.setAt] at h

/-- A put that is not at or above a place keeps whether the place holds an
owned value, the value's tag and its number of parts. -/
theorem shape_put {s t : Store} {p z : Place} {h : Option Held} (hw : s.put p h = some t)
    (hc : p.covers z = false) :
    ownedAt t z = ownedAt s z ∨ ∃ a b, ownedAt s z = some a ∧ ownedAt t z = some b ∧
      a.tag? = b.tag? ∧ a.partCount = b.partCount := by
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
          by simp only [ownedAt, Store.get?, Store.root?_setRoot_self], setAt_shape hx⟩
      | cons k zp =>
        obtain ⟨x, u, u', _, hroot, hx, rfl⟩ :=
          put_part (show s.put ⟨pr, k :: (zp ++ i :: rest)⟩ h = some t from hw)
        obtain ⟨a, b, h1, h2, h3⟩ := setAt_above (k :: zp) i rest u u' x hx
        exact ⟨a, b, by simp only [ownedAt, Store.get?, hroot, h1, Option.map_some],
          by simp only [ownedAt, Store.get?, Store.root?_setRoot_self, h2, Option.map_some], setAt_shape h3⟩

theorem shape_put_none {s t : Store} {p z : Place} {h : Option Held} (hw : s.put p h = some t)
    (hc : p.covers z = false) (hs : ownedAt s z = none) : ownedAt t z = none := by
  rcases shape_put hw hc with he | ⟨a, _, ha, _⟩
  · rw [he, hs]
  · rw [hs] at ha
    cases ha

theorem shape_put_some {s t : Store} {p z : Place} {h : Option Held} (hw : s.put p h = some t)
    (hc : p.covers z = false) {a : Owned} (hs : ownedAt s z = some a) :
    ∃ b, ownedAt t z = some b ∧ a.tag? = b.tag? ∧ a.partCount = b.partCount := by
  rcases shape_put hw hc with he | ⟨a', b, ha, hb, h1, h2⟩
  · exact ⟨a, he.trans hs, rfl, rfl⟩
  · rw [hs] at ha
    cases ha
    exact ⟨b, hb, h1, h2⟩

theorem ownedAt_put {s t : Store} {p z : Place} {h : Option Held} (hw : s.put p h = some t)
    (ho : p.overlaps z = false) : ownedAt t z = ownedAt s z := by
  simp only [ownedAt, get?_put_apart hw ho]

/-! ## The parts of an observation, step by step

Each lemma gives the parts one step of an observation's path adds, with the
layout it reads named, so the induction of `observe_put` compares the parts
of two stores part by part. -/

/-- The descriptors a layout lookup depends on, as an observation lists them. -/
def depParts (σ : StateSetting) (ty : σ.Ty) (vp : Path) (a : Owned) (q : LayoutQuery) : List ObservedPart :=
  (layoutPaths σ ty a q).map fun r =>
    { path := vp ++ r, value := a.at? r, support := true, descriptor := true }

/-- What follows an element's subscript, given the slot it selects. -/
def slotParts (σ : StateSetting) (idx : String → Option Int) (rest : ObservationPath) (vp : Path)
    (ty el : σ.Ty) (a : Owned) : Option Nat → List ObservedPart
  | some k => { path := vp, support := true, number := some (Int.ofNat k) } ::
      observePath σ idx rest (vp ++ σ.toRelSetting.slotPath ty k) el (a.at? (σ.toRelSetting.slotPath ty k)) false
  | none => [{ path := vp, support := true }]

/-- What follows a payload step, given the scrutinee's tag. -/
def payloadParts (σ : StateSetting) (idx : String → Option Int) (rest : ObservationPath) (vp : Path)
    (ty : σ.Ty) (vn f : String) (tag : Option Nat) (a : Owned) : List ObservedPart :=
  match σ.variants ty, σ.payloadField ty vn f with
  | some vs, some (i, el) =>
    if tag.isSome && indexIn vn vs == tag then observePath σ idx rest (vp ++ [i]) el (a.at? [i]) false else []
  | _, _ => []

/-- The offsets a group selects. -/
def groupAt (σ : StateSetting) (idx : String → Option Int) (ty : σ.Ty) (a : Owned) :
    SRowSelection → Option (List Nat)
  | .interval lo hi => do
    let l ← idx lo
    let h ← idx hi
    if 0 ≤ l ∧ l ≤ h then some (List.range' l.toNat (h - l).toNat) else none
  | sel => σ.rowOffsets ty a sel idx

/-- The descriptors a group's offsets depend on. -/
def groupDeps (σ : StateSetting) (ty : σ.Ty) (vp : Path) (a : Owned) : SRowSelection → List ObservedPart
  | .interval _ _ => []
  | sel => depParts σ ty vp a (.offsets sel)

/-- What follows a group, given its offsets. -/
def offsetParts (vp : Path) (at_ : Int → List ObservedPart) : Option (List Nat) → List ObservedPart
  | none => [{ path := vp, support := true, typed := false }]
  | some offs => { path := vp, support := true } :: offs.flatMap fun i => at_ (Int.ofNat i)

section Steps

variable (idx : String → Option Int) (rest : ObservationPath) (vp : Path) (ty : σ.Ty)

theorem obs_nil (w : Option Owned) : observePath σ idx [] vp ty w false =
    [{ path := vp, value := w, typed := w.all fun x => typedHeld σ (.owned x) ty }] := by
  simp [observePath]

theorem obs_field (f : String) (w : Option Owned) : observePath σ idx (.field f :: rest) vp ty w false =
    match σ.field ty f with
    | some (i, el) =>
      if w.isSome then observePath σ idx rest (vp ++ [i]) el (w.bind fun x => x.at? [i]) false
      else [{ path := vp, support := true }]
    | none => [{ path := vp, support := true }] := by
  simp only [observePath] <;> rfl

theorem obs_payload (vn f : String) (a : Owned) :
    observePath σ idx (.payload vn f :: rest) vp ty (some a) false =
      { path := vp, support := true, number := a.tag?.map Int.ofNat } ::
        payloadParts σ idx rest vp ty vn f a.tag? a := by
  simp only [observePath, payloadParts, Option.bind_some]
  cases σ.variants ty with
  | none => rfl
  | some vs =>
    cases σ.payloadField ty vn f with
    | none => rfl
    | some e =>
      obtain ⟨i, el⟩ := e
      dsimp only
      split <;> rfl

theorem obs_measure (m : String) (a : Owned) : observePath σ idx (.measure m :: rest) vp ty (some a) false =
    depParts σ ty vp a (.measure m) ++
      [{ path := vp ++ (σ.measurePath ty a m).getD [], number := σ.measure ty m a,
         support := (σ.measurePath ty a m).isNone, backed := (σ.measurePath ty a m).isSome }] := by
  simp only [observePath, depParts, Bool.false_eq_true, ↓reduceIte, Option.bind_some] <;> rfl

theorem obs_index_none (z : Int) (a : Owned) (he : σ.element ty = none) :
    observePath σ idx (.index z :: rest) vp ty (some a) false = [{ path := vp, support := true }] := by
  simp only [observePath, he] <;> rfl

theorem obs_index (z : Int) (a : Owned) {el : σ.Ty} (he : σ.element ty = some el) :
    observePath σ idx (.index z :: rest) vp ty (some a) false =
      depParts σ ty vp a (.slot z) ++ slotParts σ idx rest vp ty el a (σ.slot ty a z) := by
  cases hk : σ.slot ty a z <;>
    simp only [observePath, depParts, slotParts, he, hk, Bool.false_eq_true, ↓reduceIte, Option.bind_some] <;> rfl

theorem obs_every (a : Owned) : observePath σ idx (.every :: rest) vp ty (some a) false =
    depParts σ ty vp a (.measure "len") ++
      ({ path := vp, support := true, number := σ.measure ty "len" a } ::
        (List.range ((σ.measure ty "len" a).getD 0).toNat).flatMap fun i =>
          observePath σ idx (.index (Int.ofNat i) :: rest) vp ty (some a) false) := by
  simp only [observePath, depParts, Bool.false_eq_true, ↓reduceIte, Option.bind_some] <;> rfl

theorem obs_group (sel : SRowSelection) (a : Owned) :
    observePath σ idx (.group sel :: rest) vp ty (some a) false =
      groupDeps σ ty vp a sel ++ offsetParts vp
        (fun z => observePath σ idx (.index z :: rest) vp ty (some a) false) (groupAt σ idx ty a sel) := by
  cases hg : groupAt σ idx ty a sel <;> cases sel <;> dsimp only [groupAt] at hg <;>
    simp only [observePath, depParts, groupDeps, offsetParts, hg, Bool.false_eq_true, ↓reduceIte,
      Option.bind_some] <;> rfl

/-- An observation of a place with no value lists the place itself. -/
theorem observe_none (step : ObservationStep) :
    ∃ part ∈ observePath σ idx (step :: rest) vp ty none false, part.path = vp := by
  cases step with
  | missing => simp [observePath]
  | field f =>
    rw [obs_field]
    cases σ.field ty f with
    | none => simp
    | some e => simp
  | payload vn f =>
    simp only [observePath, Option.bind_none, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    split <;> simp
  | measure m => simp [observePath]
  | index z => simp [observePath]
  | every => simp [observePath]
  | group sel => cases sel <;> simp [observePath]

end Steps

/-- An observation from a place lists a part at or below the place. -/
theorem observe_head (idx : String → Option Int) : ∀ (obs : ObservationPath) (vp : Path) (ty : σ.Ty) (w : Option Owned),
    ∃ part ∈ observePath σ idx obs vp ty w false, ∃ s, part.path = vp ++ s
  | [], vp, ty, w => by
    rw [obs_nil]
    exact ⟨_, List.mem_cons_self, [], (List.append_nil vp).symm⟩
  | step :: rest, vp, ty, none => by
    obtain ⟨part, hm, hp⟩ := observe_none idx rest vp ty step
    exact ⟨part, hm, [], by rw [hp, List.append_nil]⟩
  | step :: rest, vp, ty, some a => by
    have here : ∀ {l : List ObservedPart} {part : ObservedPart}, part ∈ l → part.path = vp →
        ∃ part ∈ l, ∃ s, part.path = vp ++ s :=
      fun hm hp => ⟨_, hm, [], by rw [hp, List.append_nil]⟩
    have at_ : ∀ z, ∃ part ∈ observePath σ idx (.index z :: rest) vp ty (some a) false,
        ∃ s, part.path = vp ++ s := by
      intro z
      cases he : σ.element ty with
      | none =>
        rw [obs_index_none idx rest vp ty z a he]
        exact here List.mem_cons_self rfl
      | some el =>
        rw [obs_index idx rest vp ty z a he]
        cases σ.slot ty a z with
        | none => exact here (List.mem_append_right _ List.mem_cons_self) rfl
        | some k => exact here (List.mem_append_right _ List.mem_cons_self) rfl
    cases step with
    | missing => exact here (part := { path := vp, support := true, typed := false }) (by simp [observePath]) rfl
    | field f =>
      rw [obs_field]
      cases σ.field ty f with
      | none => exact here List.mem_cons_self rfl
      | some e =>
        obtain ⟨i, el⟩ := e
        obtain ⟨part, hm, s, hs⟩ := observe_head idx rest (vp ++ [i]) el (a.at? [i])
        exact ⟨part, hm, [i] ++ s, by rw [hs, List.append_assoc]⟩
    | payload vn f =>
      rw [obs_payload]
      exact here List.mem_cons_self rfl
    | measure m =>
      rw [obs_measure]
      exact ⟨_, List.mem_append_right _ List.mem_cons_self, _, rfl⟩
    | index z => exact at_ z
    | every =>
      rw [obs_every]
      exact here (List.mem_append_right _ List.mem_cons_self) rfl
    | group sel =>
      rw [obs_group]
      cases groupAt σ idx ty a sel with
      | none => exact here (List.mem_append_right _ List.mem_cons_self) rfl
      | some offs => exact here (List.mem_append_right _ List.mem_cons_self) rfl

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

theorem flatMap_same {α β : Type} {f g : α → List β} :
    ∀ (l : List α), (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h x List.mem_cons_self,
      flatMap_same l fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- A put apart from the descriptors of a layout lookup keeps the lookup and
the descriptors. -/
theorem deps_put (laws : StateLaws σ) {s t : Store} {p z : Place} {h : Option Held} (hw : s.put p h = some t)
    {a b : Owned} (hs : ownedAt s z = some a) (ht : ownedAt t z = some b) (tag : a.tag? = b.tag?)
    (size : a.partCount = b.partCount) {ty : σ.Ty} {vp : Path} (q : LayoutQuery)
    (hd : PartsApart p vp z (depParts σ ty vp a q)) :
    SameLayout σ ty a b q ∧ depParts σ ty vp b q = depParts σ ty vp a q := by
  have ho : ∀ r ∈ layoutPaths σ ty a q, p.overlaps ⟨z.root, z.path ++ r⟩ = false := by
    intro r hr
    exact partApart_overlaps (hd _ (List.mem_map.2 ⟨r, hr, rfl⟩) r rfl) rfl
  have hl := layout_put laws ty q hw hs ht tag size ho
  refine ⟨hl, ?_⟩
  unfold depParts
  rw [← hl.1]
  apply List.map_congr_left
  intro r hr
  have he := ownedAt_put hw (ho r hr)
  rw [ownedAt_suffix t z r, ownedAt_suffix s z r, hs, ht] at he
  have he' : b.at? r = a.at? r := he
  rw [he']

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
    rw [obs_nil] at H
    have ho := partApart_overlaps (H _ List.mem_cons_self [] (List.append_nil vp).symm) rfl
    rw [List.append_nil] at ho
    rw [ownedAt_put hw ho]
  | cons step rest ih =>
    intro vp ty z H
    have hcov : p.covers z = false := covers_of_partsApart H (observe_head idx _ vp ty _)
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
        | none => rw [obs_index_none idx rest vp ty i b he, obs_index_none idx rest vp ty i a he]
        | some el =>
          rw [obs_index idx rest vp ty i a he] at hi
          obtain ⟨hl, hd⟩ := deps_put laws hw hs ht tag size (.slot i)
            (partsApart_mono hi fun _ hx => List.mem_append_left _ hx)
          have hsl : σ.slot ty b i = σ.slot ty a i := Eq.symm hl.2
          rw [obs_index idx rest vp ty i b he, obs_index idx rest vp ty i a he, hd, hsl]
          cases hk : σ.slot ty a i with
          | none => rfl
          | some k =>
            rw [hk] at hi
            have hu := under (σ.toRelSetting.slotPath ty k) el
              (partsApart_mono hi fun _ hx => List.mem_append_right _ (List.mem_cons_of_mem _ hx))
            simp only [slotParts, hu]
      cases step with
      | missing => simp only [observePath]
      | field f =>
        rw [obs_field] at H
        rw [obs_field, obs_field]
        cases hf : σ.field ty f with
        | none => rfl
        | some e =>
          obtain ⟨i, el⟩ := e
          rw [hf] at H
          exact under [i] el H
      | payload vn f =>
        rw [obs_payload] at H
        rw [obs_payload, obs_payload, ← tag]
        congr 1
        have H' := partsApart_mono H fun _ hx => List.mem_cons_of_mem _ hx
        unfold payloadParts at H' ⊢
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
        rw [obs_measure] at H
        obtain ⟨hl, hd⟩ := deps_put laws hw hs ht tag size (.measure m)
          (partsApart_mono H fun _ hx => List.mem_append_left _ hx)
        have h1 : σ.measurePath ty a m = σ.measurePath ty b m := hl.2.1
        have h2 : σ.measure ty m a = σ.measure ty m b := hl.2.2
        rw [obs_measure, obs_measure, hd, h1, h2]
      | index i => exact index i H
      | every =>
        rw [obs_every] at H
        obtain ⟨hl, hd⟩ := deps_put laws hw hs ht tag size (.measure "len")
          (partsApart_mono H fun _ hx => List.mem_append_left _ hx)
        have h2 : σ.measure ty "len" b = σ.measure ty "len" a := Eq.symm hl.2.2
        rw [obs_every, obs_every, hd, h2]
        congr 2
        exact flatMap_same _ fun i hi => index _ (partsApart_mono H fun _ hx =>
          List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨i, hi, hx⟩)))
      | group sel =>
        rw [obs_group] at H
        have hg : groupAt σ idx ty b sel = groupAt σ idx ty a sel ∧
            groupDeps σ ty vp b sel = groupDeps σ ty vp a sel := by
          have hdeps := partsApart_mono H fun _ hx => List.mem_append_left _ hx
          cases sel with
          | interval lo hi => exact ⟨rfl, rfl⟩
          | whole | measure _ | page _ | segment _ | window _ | all =>
            obtain ⟨hl, hd⟩ := deps_put laws hw hs ht tag size (.offsets _) hdeps
            exact ⟨Eq.symm (hl.2 idx), hd⟩
        rw [obs_group, obs_group, hg.1, hg.2]
        congr 1
        cases ho : groupAt σ idx ty a sel with
        | none => rfl
        | some offs =>
          rw [ho] at H
          simp only [offsetParts]
          congr 1
          exact flatMap_same _ fun i hi => index _ (partsApart_mono H fun _ hx =>
            List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨i, hi, hx⟩)))

/-! ## A range's projection across a put -/

section Projected

variable (idx : String → Option Int) (rest : ObservationPath) (ty : σ.Ty)

theorem pobs_field (f : String) (a : Owned) : observePath σ idx (.field f :: rest) [] ty (some a) true =
    match σ.field ty f with
    | some (i, el) => observePath σ idx rest [i] el (a.at? [i]) false
    | none => [{ path := [], support := true }] := by
  simp only [observePath] <;> rfl

theorem pobs_payload (vn f : String) (a : Owned) :
    observePath σ idx (.payload vn f :: rest) [] ty (some a) true =
      { path := [], support := true, number := a.tag?.map Int.ofNat } ::
        payloadParts σ idx rest [] ty vn f a.tag? a := by
  simp only [observePath, payloadParts, Option.bind_some]
  cases σ.variants ty with
  | none => rfl
  | some vs =>
    cases σ.payloadField ty vn f with
    | none => rfl
    | some e =>
      obtain ⟨i, el⟩ := e
      dsimp only
      split <;> rfl

theorem pobs_measure (m : String) (a : Owned) : observePath σ idx (.measure m :: rest) [] ty (some a) true =
    [{ path := [], support := true, number := some (Int.ofNat a.partCount), backed := false, typed := m == "len" }] := by
  simp only [observePath, ↓reduceIte, Option.map_some]

theorem pobs_index (z : Int) (a : Owned) {el : σ.Ty} (he : σ.element ty = some el) :
    observePath σ idx (.index z :: rest) [] ty (some a) true =
      if 0 ≤ z ∧ z.toNat < a.partCount then
        { path := [], support := true, number := some (Int.ofNat z.toNat) } ::
          observePath σ idx rest [z.toNat] el (a.at? [z.toNat]) false
      else [{ path := [], support := true }] := by
  by_cases hc : 0 ≤ z ∧ z.toNat < a.partCount
  · rw [ite_eq_left hc]
    simp only [observePath, he, ite_eq_left hc, ↓reduceIte, Option.bind_some] <;> rfl
  · rw [ite_eq_right hc]
    simp only [observePath, he, ite_eq_right hc, ↓reduceIte] <;> rfl

theorem pobs_every (a : Owned) : observePath σ idx (.every :: rest) [] ty (some a) true =
    { path := [], support := true, number := some (Int.ofNat a.partCount) } ::
      (List.range a.partCount).flatMap fun i =>
        observePath σ idx (.index (Int.ofNat i) :: rest) [] ty (some a) true := by
  simp only [observePath, ↓reduceIte, Option.bind_some] <;> rfl

theorem pobs_group (sel : SRowSelection) (a : Owned) :
    observePath σ idx (.group sel :: rest) [] ty (some a) true =
      offsetParts [] (fun z => observePath σ idx (.index z :: rest) [] ty (some a) true)
        (groupAt σ idx (σ.projectionTy ty) a sel) := by
  cases hg : groupAt σ idx (σ.projectionTy ty) a sel <;> cases sel <;> dsimp only [groupAt] at hg <;>
    simp only [observePath, offsetParts, hg, ↓reduceIte, Option.bind_some] <;> rfl

end Projected

/-- The observation of a range's captured elements across a put, each part
an element's or below one. -/
theorem observe_put_range (laws : StateLaws σ) {s t : Store} {p : Place} {h : Option Held}
    (hw : s.put p h = some t) (idx : String → Option Int) (obs : ObservationPath) (b : Place) (es : List Place)
    {ty el : σ.Ty} (he : σ.element ty = some el)
    (H : ∀ part ∈ observePath σ idx obs [] ty (some (projectRange s es)) true, ∀ z,
      physicalObservation (.range b es) part = some z → PartApart p z part) :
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
        physicalObservation (.range b es) part = some z → PartApart p z part) →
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
          physicalObservation (.range b es) part = some z → PartApart p z part) →
        observePath σ idx (.index i :: rest) [] ty (some (projectRange t es)) true =
          observePath σ idx (.index i :: rest) [] ty (some (projectRange s es)) true := by
      intro i hi
      rw [pobs_index idx rest ty i _ he] at hi
      rw [pobs_index idx rest ty i _ he, pobs_index idx rest ty i _ he, hcount]
      split
      · rename_i hc
        rw [ite_eq_left hc] at hi
        rw [under rest i.toNat el fun part hm => hi part (List.mem_cons_of_mem _ hm)]
      · rfl
    cases step with
    | missing => simp only [observePath]
    | field f =>
      rw [pobs_field] at H
      rw [pobs_field, pobs_field]
      cases hf : σ.field ty f with
      | none => rfl
      | some e =>
        obtain ⟨i, el'⟩ := e
        rw [hf] at H
        exact under rest i el' H
    | payload vn f =>
      rw [pobs_payload] at H
      rw [pobs_payload, pobs_payload]
      have htag : (projectRange t es).tag? = (projectRange s es).tag? := rfl
      rw [htag]
      congr 1
      have H' := fun part hm => H part (List.mem_cons_of_mem _ hm)
      unfold payloadParts at H' ⊢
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
    | measure m => rw [pobs_measure, pobs_measure, hcount]
    | index i => exact index i H
    | every =>
      rw [pobs_every] at H
      rw [pobs_every, pobs_every, hcount]
      congr 1
      exact flatMap_same _ fun i hi => index _ fun part hm =>
        H part (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨i, hi, hm⟩))
    | group sel =>
      rw [pobs_group] at H
      have hg : groupAt σ idx (σ.projectionTy ty) (projectRange t es) sel =
          groupAt σ idx (σ.projectionTy ty) (projectRange s es) sel := by
        cases sel with
        | interval lo hi => rfl
        | whole | measure _ | page _ | segment _ | window _ | all =>
          exact laws.projection_offsets ty el _ _ _ idx he hcount
      rw [pobs_group, pobs_group, hg]
      cases ho : groupAt σ idx (σ.projectionTy ty) (projectRange s es) sel with
      | none => rfl
      | some offs =>
        rw [ho] at H
        simp only [offsetParts]
        congr 1
        exact flatMap_same _ fun i hi => index _ fun part hm =>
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
  | range b es =>
    simp only [captureTyped, Bool.and_eq_true] at hct
    have hm : mode.isSome = true := hct.1.1.1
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
    simp only [hacap, hcur, observed, hidx, List.all_eq_true, List.mem_flatMap, Bool.and_eq_true] at hap
    unfold observed
    dsimp only
    apply flatMap_same
    intro path hpath
    apply captured_put laws hw _ path hct
    intro part hm z hz
    have hpart := (hap part ⟨path, hpath, hm⟩).2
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

/-! ## A place for a root no node names -/

/-- Whether a node's content reads the place of no root of a name. -/
def offRoot (root : String) (n : SNode σ) : Bool :=
  match n.kind with
  | .val (.summary ts) | .val (.ref ts) => ts.all (·.root != root)
  | .val (.slot _ src _) | .val (.projection _ src)
  | .ver (.slots _ src _ _) | .ver (.region _ src _) => src.root != root
  | _ => true

theorem nodeContent_place (v : SValuation) (g : String → Option Place) {root : String}
    (hg : ∀ r, r ≠ root → g r = v.place r) (memo : List (String × Option Held)) (tyOf : String → Option σ.Ty)
    (n : SNode σ) (hn : offRoot root n = true) :
    nodeContent σ { v with place := g } memo tyOf n = nodeContent σ v memo tyOf n := by
  obtain ⟨nm, kind, ty⟩ := n
  cases kind with
  | val sv =>
    cases sv with
    | slot ver src path =>
      change (src.root != root) = true at hn
      have h := hg src.root (by simpa using hn)
      simp only [nodeContent, h]
    | projection ver src =>
      change (src.root != root) = true at hn
      have h := hg src.root (by simpa using hn)
      simp only [nodeContent, h]
    | ref ts =>
      change ts.all (·.root != root) = true at hn
      have hs : RefTarget.selected { v with place := g } memo = RefTarget.selected v memo := rfl
      cases hf : ts.find? (RefTarget.selected v memo) with
      | none => simp only [nodeContent, hs, hf]
      | some t =>
        have h := hg t.root (by simpa using List.all_eq_true.1 hn t (List.mem_of_find?_eq_some hf))
        simp only [nodeContent, hs, hf, h]
    | _ => rfl
  | ver vr =>
    cases vr with
    | slots old src path wk =>
      change (src.root != root) = true at hn
      have h := hg src.root (by simpa using hn)
      simp only [nodeContent, h]
    | region old src row =>
      change (src.root != root) = true at hn
      have h := hg src.root (by simpa using hn)
      simp only [nodeContent, h]
    | _ => rfl

theorem foldMemo_place (v : SValuation) (g : String → Option Place) {root : String}
    (hg : ∀ r, r ≠ root → g r = v.place r) (tyOf : String → Option σ.Ty) :
    ∀ (ns : List (SNode σ)), (∀ n ∈ ns, offRoot root n = true) →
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
    (hg : ∀ r, r ≠ root → g r = v.place r) (st : State σ) (hoff : ∀ n ∈ st.nodes, offRoot root n = true) :
    evalAll σ { v with place := g } st = evalAll σ v st :=
  foldMemo_place v g hg st.tyOf st.nodes hoff

/-! ## Coverage of a larger state -/

theorem has_of_node {st : State σ} {n : SNode σ} (hn : n ∈ st.nodes) : st.has n.name = true := by
  unfold State.has State.node?
  cases hf : st.nodes.find? (·.name == n.name) with
  | none => exact absurd (List.find?_eq_none.1 hf n hn) (by simp)
  | some m => rfl

theorem has_sub {st st' : State σ} (hsub : ∀ n ∈ st.nodes, n ∈ st'.nodes) {x : String}
    (h : st.has x = true) : st'.has x = true := by
  obtain ⟨n, hn, rfl⟩ := node_of_has h
  exact has_of_node (hsub n hn)

theorem node?_sub {st st' : State σ} (hw : st.WellFormed = true) (hw' : st'.WellFormed = true)
    (hsub : ∀ n ∈ st.nodes, n ∈ st'.nodes) {x : String} (h : st.has x = true) : st'.node? x = st.node? x := by
  obtain ⟨n, hn, rfl⟩ := node_of_has h
  rw [node?_of_mem (wf_parts hw).1 hn, node?_of_mem (wf_parts hw').1 (hsub n hn)]

/-- A name that is a node of the smaller state, or of neither, has one type
and one content in both. -/
theorem same_name (v : SValuation) {st st' : State σ} (hw : st.WellFormed = true) (hw' : st'.WellFormed = true)
    (hsub : ∀ n ∈ st.nodes, n ∈ st'.nodes) {y : String} (hy : st.has y = true ∨ st'.has y = false) :
    st'.has y = st.has y ∧ st'.tyOf y = st.tyOf y ∧
      contentIn (evalAll σ v st') y = contentIn (evalAll σ v st) y := by
  rcases hy with hy | hy
  · have hn := node?_sub hw hw' hsub hy
    refine ⟨by unfold State.has; rw [hn], by unfold State.tyOf; rw [hn], ?_⟩
    obtain ⟨n, hm, rfl⟩ := node_of_has hy
    exact content_sub v hw hw' hsub n hm
  · have hy0 : st.has y = false := by
      cases hh : st.has y with
      | false => rfl
      | true =>
        rw [has_sub hsub hh] at hy
        cases hy
    have none_of : ∀ {s : State σ}, s.has y = false → contentIn (evalAll σ v s) y = none := by
      intro s hs
      cases hc : contentIn (evalAll σ v s) y with
      | none => rfl
      | some h =>
        obtain ⟨n, hn, rfl⟩ := node_of_content hc
        rw [has_of_node hn] at hs
        cases hs
    refine ⟨by rw [hy, hy0], ?_, by rw [none_of hy, none_of hy0]⟩
    unfold State.tyOf
    rw [node?_none_of_has hy, node?_none_of_has hy0]

theorem has_of_isVer {st : State σ} {x : String} (h : st.isVer x = true) : st.has x = true := by
  unfold State.isVer at h
  unfold State.has
  cases hn : st.node? x with
  | none => rw [hn] at h; cases h
  | some n => rfl

theorem isVer_sub {st st' : State σ} (hw : st.WellFormed = true) (hw' : st'.WellFormed = true)
    (hsub : ∀ n ∈ st.nodes, n ∈ st'.nodes) {x : String} (h : st.isVer x = true) : st'.isVer x = true := by
  unfold State.isVer at h ⊢
  rw [node?_sub hw hw' hsub (has_of_isVer h)]
  exact h

theorem isVer_of_root {st : State σ} (hw : st.WellFormed = true) {r : String × String} (hr : r ∈ st.roots) :
    st.isVer r.2 = true := by
  simp only [State.WellFormed, Bool.and_eq_true] at hw
  have hk := hw.2.1.1.1
  unfold State.nodeKinds at hk
  exact List.all_eq_true.1 (Bool.and_eq_true_iff.1 hk).1 r hr

/-- A formal root is one `known` lists and no name in scope reads. -/
theorem formal?_eq (st : State σ) (r : String) :
    st.formal? r = if st.names.any (·.2 == r) then none else st.known.lookup r := by
  unfold State.formal?
  cases st.known with
  | nil => simp
  | cons k ks => cases st.names.any (·.2 == r) <;> rfl

theorem formal?_parts {st : State σ} (hw : st.WellFormed = true) {r : String} {d : FormalReads}
    (h : st.formal? r = some d) : st.isVer (entryVerName r) = true ∧ st.isVal d.capture = true := by
  rw [formal?_eq] at h
  split at h
  · cases h
  · simp only [State.WellFormed, Bool.and_eq_true] at hw
    have hk := List.all_eq_true.1 hw.2.2.2.2 (r, d) (mem_of_lookup _ h)
    simp only [Bool.and_eq_true] at hk
    exact ⟨hk.1.2, hk.2⟩

theorem contentValue_same {memo memo' : List (String × Option Held)} {x y : String}
    (h : contentIn memo x = contentIn memo' y) : contentValue memo x = contentValue memo' y := by
  unfold contentValue
  rw [h]

/-- A root of a state agrees with the stores in a larger one, where the
nodes added are no parameter's version at entry. -/
theorem rootAgreement_grow (v : SValuation) {st st' : State σ} (hw : st.WellFormed = true)
    (hw' : st'.WellFormed = true) (hsub : ∀ n ∈ st.nodes, n ∈ st'.nodes)
    (hnew : ∀ n ∈ st'.nodes, n ∈ st.nodes ∨ ∀ x, n.name ≠ entryVerName x) {r : String × String}
    (hr : r ∈ st.roots) (hform : st'.formal? r.1 = st.formal? r.1) {entry now : Store} {p : Place}
    (h : RootAgreement st (evalAll σ v st) entry now r.1 r.2 p) :
    RootAgreement st' (evalAll σ v st') entry now r.1 r.2 p := by
  have hentry : ∀ x, st.has (entryVerName x) = true ∨ st'.has (entryVerName x) = false := by
    intro x
    cases hh : st'.has (entryVerName x) with
    | false => exact Or.inr rfl
    | true =>
      obtain ⟨n, hn, hne⟩ := node_of_has hh
      rcases hnew n hn with hm | hm
      · rw [← hne]
        exact Or.inl (has_of_node hm)
      · exact absurd hne (hm x)
  have hver := isVer_of_root hw hr
  have hv := same_name v hw hw' hsub (Or.inl (has_of_isVer hver))
  have he := fun x => same_name v hw hw' hsub (hentry x)
  unfold RootAgreement at h ⊢
  rw [hform]
  cases hf : st.formal? r.1 with
  | none =>
    simp only [hf] at h ⊢
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨h1.trans hv.2.2.symm, fun c ty hc hty => h2 c ty hc (hv.2.1.symm.trans hty), fun hhas => ?_⟩
    obtain ⟨h4, h5⟩ := h3 ((he r.1).1.symm.trans hhas)
    exact ⟨h4.trans (he r.1).2.2.symm, fun c ty hc hty => h5 c ty hc ((he r.1).2.1.symm.trans hty)⟩
  | some d =>
    simp only [hf] at h ⊢
    obtain ⟨hev, hcv⟩ := formal?_parts hw hf
    have hcap := same_name v hw hw' hsub (Or.inl (has_of_isVal hcv))
    exact formalAgreement_of_lookups (st := st) (fun x _ => ⟨(he x).2.1.symm, (he x).2.2.symm⟩)
      hcap.2.2.symm (he d.parameter).2.2.symm (contentValue_same (he r.1).2.2.symm)
      (contentValue_same hv.2.2.symm) (he r.1).2.1.symm hv.2.1.symm
      (isVer_sub hw hw' hsub hev) (isVer_sub hw hw' hsub hver) h

/-- What `FactsHold` asks of one fact whose condition holds. -/
def FactTrue (σ : StateSetting) (st : State σ) (a : ArrivalAt σ) (v : SValuation) (f : Fact) : Prop :=
  (f.Selected (frameOf σ st (evalAll σ v st) a.entry a.store a.history) →
    Holds σ.toRelSetting (frameOf σ st (evalAll σ v st) a.entry a.store a.history) f.stated) ∧
  (f.source = .type → ∀ x ∈ f.stated.names, st.isVal x = true → (contentIn (evalAll σ v st) x).isSome = true)

/-- A fact of a covering state is true in a larger one. -/
theorem factTrue_grow {st st' : State σ} (hw : st.WellFormed = true) (hw' : st'.WellFormed = true)
    (hsub : ∀ n ∈ st.nodes, n ∈ st'.nodes) {a : ArrivalAt σ} {v : SValuation} {f : Fact} (hf : f ∈ st.facts)
    (h : FactTrue σ st a v f) : FactTrue σ st' a v f := by
  have hfs := (wf_parts hw).2.2.2 f hf
  have hr : st.routeReads f.route = true := by
    simp only [State.WellFormed, Bool.and_eq_true, List.all_eq_true] at hw
    exact (hw.2.1.2 f hf).1
  refine ⟨fun hsel => (holds_sub v hw hw' hsub a.entry a.store a.history f.stated hfs.1 hfs.2).1 (h.1 ?_), ?_⟩
  · unfold Fact.Selected at hsel ⊢
    cases he : f.route with
    | none => trivial
    | some p =>
      obtain ⟨x, tag⟩ := p
      rw [he] at hsel hr
      simp only [State.routeReads, Bool.and_eq_true] at hr
      exact (holds_sub v hw hw' hsub a.entry a.store a.history (routeTest x tag) hr.2 rfl).2 hsel
  · intro hty x hx hval
    have hcase := fact_name_cases hw' hfs.1 x hx
    have hhas : st.has x = true := by
      rcases hcase with hh | hh
      · exact hh
      · rw [has_of_isVal hval] at hh
        cases hh
    rw [(same_name v hw hw' hsub hcase).2.2]
    refine h.2 hty x hx ?_
    unfold State.isVal at hval ⊢
    rw [node?_sub hw hw' hsub hhas] at hval
    exact hval

/-- A larger state covers an arrival the smaller one covers, where each of
its roots is the smaller state's, a formal exactly where it was, or agrees
with the stores, and each of its facts is the smaller state's or true. -/
theorem coversUnder_grow {st st' : State σ} (hw : st.WellFormed = true) (hw' : st'.WellFormed = true)
    (hsub : ∀ n ∈ st.nodes, n ∈ st'.nodes)
    (hnew : ∀ n ∈ st'.nodes, n ∈ st.nodes ∨ ∀ x, n.name ≠ entryVerName x) (hjoins : st'.joins = st.joins)
    {a : ArrivalAt σ} {v : SValuation} (hc : CoversUnder σ st a v)
    (hroots : ∀ r ∈ st'.roots, (r ∈ st.roots ∧ st'.formal? r.1 = st.formal? r.1) ∨
      ∃ p, a.place r.1 = some p ∧ RootAgreement st' (evalAll σ v st') a.entry a.store r.1 r.2 p)
    (hfacts : ∀ f ∈ st'.facts, f ∈ st.facts ∨ (v.holds f.cond = true → FactTrue σ st' a v f)) :
    CoversUnder σ st' a v := by
  obtain ⟨ht, hp, hch, hr, hf⟩ := hc
  refine ⟨ht, hp, ?_, ?_, ?_⟩
  · intro e he hh
    rw [hjoins] at he
    exact hch e he hh
  · intro r hm
    rcases hroots r hm with ⟨hold, hform⟩ | hag
    · obtain ⟨p, hpl, hag⟩ := hr r hold
      exact ⟨p, hpl, rootAgreement_grow v hw hw' hsub hnew hold hform hag⟩
    · exact hag
  · intro f hm hh
    rcases hfacts f hm with hold | hnewf
    · exact factTrue_grow hw hw' hsub hold (hf f hold hh)
    · exact hnewf hh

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
    (hn : ∀ f ∈ st'.facts, st.facts.all (·.id != f.id) = true → P f → FactTrue σ st a v f) :
    CoversUnder σ st' a v := by
  have hnew := h.new
  obtain ⟨fs, rfl⟩ := h.shape
  obtain ⟨ht, hp, hch, hr, hf⟩ := hc
  refine ⟨ht, hp, hch, hr, ?_⟩
  intro f hm hh
  rcases hnew f hm with hold | ⟨hall, hP⟩
  · exact hf f hold hh
  · exact hn f hm hall hP

end AddsFacts

theorem actOutput_same {st : State σ} {act : Act σ} (v : SValuation) : ActOutput st act v v :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-! ## A root's leaving scope and a selection's arm -/

theorem leave_covers {st : State σ} {a a' : ArrivalAt σ} {v : SValuation} {root : String}
    (hc : CoversUnder σ st a v) (hact : ActTaken σ st v a a' (.leave root)) :
    ∃ w, CoversUnder σ (st.perform (.leave root)) a' w ∧ ActOutput st (.leave root) v w := by
  obtain ⟨rfl, _⟩ := hact
  refine ⟨v, ?_, actOutput_same v⟩
  obtain ⟨ht, hp, hch, hr, hf⟩ := hc
  have hev : evalAll σ v (st.leave root) = evalAll σ v st := evalAll_of_nodes v rfl
  show CoversUnder σ (st.leave root) a' v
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
  exact ⟨fun _ => hf f hm hall, fun ht => by rw [hsrc] at ht; cases ht⟩

/-! ## A branch's edge -/

theorem filter_some_eq {α : Type} {p : α → Bool} : ∀ {o : Option α} {a : α}, o.filter p = some a → o = some a
  | none, _, h => by simp [Option.filter] at h
  | some b, a, h => by
    cases hp : p b with
    | false => simp [Option.filter, hp] at h
    | true => simpa [Option.filter, hp] using h

theorem canon_of_has {st : State σ} (hw : st.WellFormed = true) {x : String} (h : st.has x = true) :
    st.canon x = x := by
  unfold State.canon
  cases hl : st.aliases.lookup x with
  | none => rfl
  | some y =>
    exfalso
    simp only [State.WellFormed, Bool.and_eq_true] at hw
    have ha := List.all_eq_true.1 hw.2.2.2.1 (x, y) (mem_of_lookup _ hl)
    have ha' : (!st.has x) = true := ha
    rw [h] at ha'
    cases ha'

/-- The root of the frame of a state's values a value with a content gives. -/
theorem frame_entry {st : State σ} (hw : st.WellFormed = true) (v : SValuation) (entry now : Store)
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

theorem content_owned {memo : List (String × Option Held)} {x : String} {w : Owned}
    (h : contentValue memo x = some w) : contentIn memo x = some (.owned w) := by
  unfold contentValue at h
  split at h
  · rename_i w' hc
    cases h
    exact hc
  · cases h

/-- The term a value is in a relation has the value's content. -/
theorem termOf_value {st : State σ} (hw : st.WellFormed = true) (v : SValuation) (entry now : Store)
    (history : σ.History) {x : String} (hx : st.isVal (st.canon x) = true) {w : Owned}
    (hc : contentIn (evalAll σ v st) (st.canon x) = some (.owned w)) :
    evalVal σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now history) (st.termOf x) =
      some (Val.ofOwned w) := by
  have name : evalVal σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now history) (.name (st.canon x)) =
      some (Val.ofOwned w) := by
    obtain ⟨e, he, hh, _⟩ := frame_entry hw v entry now history hx hc
    have hb : List.lookup (st.canon x) (frameOf σ st (evalAll σ v st) entry now history).bound = none := rfl
    simp only [evalVal, hb, he, hh]
  obtain ⟨hnr, hro, _, _⟩ := wf_parts hw
  obtain ⟨n, hn, hne, sv, hk⟩ := isVal_mem hx
  have hnode := node?_of_mem hnr hn
  have hev : contentIn (evalAll σ v st) n.name = evalNode σ v (evalAll σ v st) st.tyOf n :=
    fold_content v st.tyOf st.nodes hnr hro n hn
  rw [hne] at hnode hev
  rw [hc, evalNode_val hk] at hev
  have hcon := filter_some_eq hev.symm
  obtain ⟨nm, kind, ty⟩ := n
  dsimp only at hk
  subst hk
  unfold State.termOf
  rw [hnode]
  cases sv with
  | lit u =>
    cases u with
    | int b s z =>
      have hu : some (Held.owned (.int b s z)) = some (.owned w) := hcon
      cases hu
      rfl
    | _ => exact name
  | _ => exact name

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
        have hcan := canon_of_has hw (has_of_isVal ha)
        have ht := termOf_value hw v entry now history (x := a) (w := x) (by rw [hcan]; exact ha)
          (by rw [hcan]; exact content_owned hx)
        have ih := evalVals_operands hw v entry now history args xs
          (fun b hb => hval b (List.mem_cons_of_mem _ hb)) hr
        simp only [List.foldr_cons, evalVals, ht, ih, List.map_cons]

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
    obtain ⟨e, he, hh, het⟩ := frame_entry hw v entry now history hval hc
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
    obtain ⟨hnr, hro, _, _⟩ := wf_parts hw
    obtain ⟨nd, hn, hne, sv, hk⟩ := isVal_mem hval
    have hnode := node?_of_mem hnr hn
    have hev : contentIn (evalAll σ v st) nd.name = evalNode σ v (evalAll σ v st) st.tyOf nd :=
      fold_content v st.tyOf st.nodes hnr hro nd hn
    rw [hne] at hnode hev
    rw [hc, evalNode_val hk] at hev
    have hcon := filter_some_eq hev.symm
    obtain ⟨nm, kind, ty⟩ := nd
    dsimp only at hk
    subst hk
    cases sv with
    | row r args =>
      have hargs : args.all st.isVal = true ∧ st.truthOperands r args = true := by
        have hw' := hw
        simp only [State.WellFormed, Bool.and_eq_true] at hw'
        have hk := hw'.2.1.1.1
        unfold State.nodeKinds at hk
        have h := List.all_eq_true.1 (Bool.and_eq_true_iff.1 hk).2 _ hn
        exact Bool.and_eq_true_iff.1 h
      have hvals : ∀ a ∈ args, st.isVal a = true := List.all_eq_true.1 hargs.1
      have hrow : ((args.mapM (contentValue (evalAll σ v st))).bind (σ.apply r)).map Held.owned =
          some (.owned (Owned.bool b)) := hcon
      obtain ⟨z, hz, hzb⟩ := WinFacts.map_some hrow
      cases hzb
      obtain ⟨ws, hws, happ⟩ := Option.bind_eq_some_iff.1 hz
      -- An operand's relation, given its truth.
      have sub : ∀ a ∈ args, (σ.rowTruth r).isSome = true → ∀ p,
          contentValue (evalAll σ v st) a = some (Owned.bool p) →
          evalRel σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now history) (st.statedBy n a) = some p := by
        intro a ha hsome p hp
        have hcan := canon_of_has hw (has_of_isVal (hvals a ha))
        have htr : st.tyOf a = some σ.truth := by
          have h := hargs.2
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
          exact content_owned hp
      have term : ∀ a ∈ args, ∀ x, contentValue (evalAll σ v st) a = some x →
          evalVal σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now history) (st.termOf a) =
            some (Val.ofOwned x) := by
        intro a ha x hx
        have hcan := canon_of_has hw (has_of_isVal (hvals a ha))
        exact termOf_value hw v entry now history (by rw [hcan]; exact hvals a ha)
          (by rw [hcan]; exact content_owned hx)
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
        obtain ⟨t, ht, hbt⟩ := laws.row_cmp r op x y _ (st.termOf a) (st.termOf a') _ hcmp happ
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

theorem mapLeg_none {st : State σ} {m : ReadMap} (h : m.requests = some []) (x ref : String) (t : RefTarget)
    (target : σ.Ty) (atEntry activation : Bool) (ver name : String) :
    st.mapLeg m x ref t target atEntry activation ver name = (st, m, none) := by
  have hr : m.requested x atEntry = some [] := by simp [ReadMap.requested, h]
  unfold State.mapLeg
  simp [hr]

theorem guardRead_none (st : State σ) (ts : List RefTarget) : st.guardRead ts none = (st, none) := by
  unfold State.guardRead
  cases ts <;> rfl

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
  unfold State.mapSelections
  split
  · cases entry with
    | none =>
      simp only [mapLeg_none h.requests, guardRead_none, Option.isNone_none, Bool.and_self, Bool.or_true, ↓reduceIte]
      exact ⟨trivial, h.requests, h.inputs, both _ h.deref, both _ h.entryDeref⟩
    | some e =>
      simp only [mapLeg_none h.requests, guardRead_none, Option.isNone_none, Bool.and_self, Bool.or_true, ↓reduceIte]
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

theorem foldl_inv {α β : Type} (P : β → Prop) (g : β → α → β) (hg : ∀ b a, P b → P (g b a)) :
    ∀ (l : List α) (b : β), P b → P (l.foldl g b)
  | [], _, h => h
  | a :: l, b, h => foldl_inv P g hg l (g b a) (hg b a h)

theorem valuesFor_unasked (st : State σ) (xs : List String) (ev : String → Option String) :
    (∀ f ∈ st.facts, f ∈ (st.valuesFor xs ev (some [])).1.facts) ∧ Unasked (st.valuesFor xs ev (some [])).2 := by
  unfold State.valuesFor
  dsimp only
  refine foldl_inv (fun acc : State σ × ReadMap => (∀ f ∈ st.facts, f ∈ acc.1.facts) ∧ Unasked acc.2) _ ?_ _ _
    ⟨fun _ hf => hf, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  intro acc x h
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
  refine hadd.covers hcovT fun f hm hall hsrc => ⟨fun _ => ?_, fun ht => by rw [hsrc] at ht; cases ht⟩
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

/-- A new name is no parameter's version at entry. -/
theorem fresh_ne_entry {st : State σ} {x : String} (h : st.fresh x = true) (y : String) : x ≠ entryVerName y := by
  intro he
  subst he
  have hs : (entryVerName y).startsWith "entry " = true := by
    unfold entryVerName
    rw [String.startsWith_string_iff, String.toList_append]
    exact ⟨_, rfl⟩
  unfold State.fresh State.madeByTransfer at h
  rw [hs] at h
  simp at h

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
    (hoff : ∀ n ∈ st'.nodes, offRoot root n = true)
    (hroots : st'.roots = (root, ver) :: st.roots.filter (·.1 != root)) (hjoins : st'.joins = st.joins)
    (hform : ∀ r, r ≠ root → st'.formal? r = st.formal? r) (hformR : st'.formal? root = none)
    (hp : a'.place root = some p) (hcontent : a'.store.get? p = contentIn (evalAll σ v st') ver)
    (htyped : StoreTyped σ st' a') (hentry : st'.has (entryVerName root) = false)
    (hfacts : ∀ f ∈ st'.facts, f ∈ st.facts ∨ (v.holds f.cond = true → FactTrue σ st' a' v f)) :
    ∃ w, CoversUnder σ st' a' w ∧ KeepsInputs st v w ∧ evalAll σ w st' = evalAll σ v st' := by
  have hg : ∀ r, r ≠ root → a'.place r = v.place r := fun r hr => by rw [hplace r hr, hc.2.1]
  have hev := evalAll_place_fresh v a'.place hg st fun n hn => hoff n (hsub n hn)
  have hev' := evalAll_place_fresh v a'.place hg st' hoff
  refine ⟨{ v with place := a'.place }, ?_, fun n _ => by rw [hev], hev'⟩
  have hcov : CoversUnder σ st a' { v with place := a'.place } :=
    coversExcept_none (storeChange σ st a a' v { v with place := a'.place } (fun _ => false) hw hc rfl rfl hev
      hent htook (fun r hr => hplace r.1 (ne_of_rootVer_none st.roots hno r hr)) hconst hreads)
  refine coversUnder_grow hw hw' hsub hnew hjoins hcov ?_ ?_
  · intro r hr
    rw [hroots] at hr
    rcases List.mem_cons.1 hr with rfl | hr
    · refine Or.inr ⟨p, hp, ?_⟩
      unfold RootAgreement
      simp only [hformR]
      refine ⟨by rw [hev']; exact hcontent, fun h ty hg ht => ?_, fun hh => ?_⟩
      · exact typed_of_storeTyped htyped (by rw [hroots]; exact List.mem_cons_self) hformR hp hg ht
      · rw [hentry] at hh
        cases hh
    · obtain ⟨hold, hne⟩ := List.mem_filter.1 hr
      exact Or.inl ⟨hold, hform r.1 (by simpa using hne)⟩
  · intro f hf
    rcases hfacts f hf with hold | hn
    · exact Or.inl hold
    · refine Or.inr fun hh => ?_
      unfold FactTrue
      rw [hev']
      exact hn hh

/-! ## A binding's coming to exist -/

theorem addNode_known (st : State σ) (name : String) (k : NodeKind) (ty : σ.Ty) :
    (st.addNode name k ty).known = st.known := by
  unfold State.addNode
  split <;> rfl

theorem addNode_names (st : State σ) (name : String) (k : NodeKind) (ty : σ.Ty) :
    (st.addNode name k ty).names = st.names := by
  unfold State.addNode
  split <;> rfl

/-- The parts of a fresh placement's formation. -/
theorem placementFresh_parts {st : State σ} {root : String} (h : st.placementFresh root = true) :
    st.rootVer root = none ∧ st.has (entryVerName root) = false ∧ ∀ n ∈ st.nodes, offRoot root n = true := by
  unfold State.placementFresh at h
  simp only [Bool.and_eq_true] at h
  refine ⟨Option.isNone_iff_eq_none.1 h.1.1, by simpa using h.1.2, fun n hn => ?_⟩
  have h' := List.all_eq_true.1 h.2 n hn
  unfold offRoot
  exact h'

theorem not_has_of_fresh {st : State σ} {x : String} (h : st.fresh x = true) : st.has x = false := by
  unfold State.fresh at h
  simp only [Bool.and_eq_true] at h
  simpa using h.1.1.1

theorem has_new {st st' : State σ} (hnew : ∀ n ∈ st'.nodes, n ∈ st.nodes ∨ ∀ x, n.name ≠ entryVerName x)
    {x : String} (h : st.has (entryVerName x) = false) : st'.has (entryVerName x) = false := by
  cases hh : st'.has (entryVerName x) with
  | false => rfl
  | true =>
    obtain ⟨n, hn, hne⟩ := node_of_has hh
    rcases hnew n hn with hm | hm
    · rw [← hne, has_of_node hm] at h
      cases h
    · exact absurd hne (hm x)

theorem declare_covers (hx : TransfersExtend) (laws : StateLaws σ) {st : State σ} (hw : st.WellFormed = true)
    {a a' : ArrivalAt σ} {v : SValuation} {x root y ver : String}
    (hform : (Act.declare x root y ver : Act σ).formedIn st = true) (hc : CoversUnder σ st a v)
    (hact : ActTaken σ st v a a' (.declare x root y ver)) :
    ∃ w, CoversUnder σ (st.perform (.declare x root y ver)) a' w ∧ ActOutput st (.declare x root y ver) v w := by
  have hw' := ((hx σ (fun _ _ => false) laws).2.1 st _ hw hform).2
  obtain ⟨p, hp, hput, hent, htook, hplace, hconst, hfresh, htyped⟩ := hact
  have hform' : (st.fresh ver && st.placementFresh root && st.readsVal y) = true := hform
  simp only [Bool.and_eq_true] at hform'
  obtain ⟨⟨hver, hpl⟩, hy⟩ := hform'
  obtain ⟨hno, hnoEntry, hoff⟩ := placementFresh_parts hpl
  have hyv : st.isVal (st.canon y) = true := hy
  obtain ⟨m, hm, hmn, _⟩ := isVal_mem hyv
  obtain ⟨ty, hty⟩ := tyOf_of_node ⟨m, hm, hmn⟩
  have hhas := not_has_of_fresh hver
  have hst : st.perform (.declare x root y ver) =
      { (st.addNode ver (.ver (.value (st.canon y))) ty).setRoot root ver with names := (x, root) :: st.names } := by
    show st.declare x root y ver = _
    simp only [State.declare, hty]
  have hnodes : (st.perform (.declare x root y ver)).nodes =
      { name := ver, kind := .ver (.value (st.canon y)), ty } :: st.nodes := by
    rw [hst]
    exact addNode_nodes st ver _ ty hhas
  have hroots : (st.perform (.declare x root y ver)).roots = (root, ver) :: st.roots.filter (·.1 != root) := by
    rw [hst]
    show (root, ver) :: (st.addNode ver _ ty).roots.filter (·.1 != root) = _
    rw [addNode_roots]
  have hjoins : (st.perform (.declare x root y ver)).joins = st.joins := by
    rw [hst]
    exact addNode_joins st ver _ ty
  have hfacts : (st.perform (.declare x root y ver)).facts = st.facts := by
    rw [hst]
    exact addNode_facts st ver _ ty
  have hknown : (st.perform (.declare x root y ver)).known = st.known := by
    rw [hst]
    exact addNode_known st ver _ ty
  have hnames : (st.perform (.declare x root y ver)).names = (x, root) :: st.names := by rw [hst]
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
      · rfl
      · exact hoff n hn)
    hroots hjoins
    (by
      intro r hr
      rw [formal?_eq, formal?_eq, hknown, hnames, List.any_cons]
      have hne : (root == r) = false := by simpa using fun he : root = r => hr he.symm
      show (if ((root == r) || _) = true then _ else _) = _
      rw [hne, Bool.false_or])
    (by rw [formal?_eq, hnames]; simp)
    hp hcontent htyped (has_new hnew hnoEntry)
    (fun f hf => Or.inl (by rw [← hfacts]; exact hf))
  exact ⟨w, hcw, hkw, fun _ _ => by rw [hew]⟩

/-! ## The entry of an atomic statement's block -/

/-- A type's facts of a value read the value alone. -/
theorem typeFacts_names {x : String} {ty : σ.Ty} {s : Stated} (hs : s ∈ typeFacts σ x ty) :
    ∀ y ∈ s.names, y = x := by
  have names : ∀ r : Rel, (∀ t ∈ r.reads, t = .name x) → ∀ y ∈ Stated.names (.rel r), y = x := by
    intro r hr y hy
    have hy' : y ∈ (r.reads.filterMap Term.root?).eraseDups := hy
    rw [List.mem_eraseDups, List.mem_filterMap] at hy'
    obtain ⟨t, ht, hty⟩ := hy'
    rw [hr t ht] at hty
    exact (Option.some.inj hty).symm
  have tag : ∀ (ws : List String) (r : Rel), (∀ t ∈ r.reads, t = .name x) →
      ∀ t ∈ (ws.foldl (fun r w => .truth2 .bor r (.isV (.name x) false w)) r).reads, t = .name x := by
    intro ws
    induction ws with
    | nil => exact fun r hr => hr
    | cons w ws ih =>
      intro r hr
      rw [List.foldl_cons]
      apply ih
      intro t ht
      have ht' : t ∈ r.reads ++ (Rel.isV (.name x) false w).reads := ht
      rcases List.mem_append.1 ht' with ht' | ht'
      · exact hr t ht'
      · simpa [Rel.reads, Term.reads, Term.norm, Term.normAt, Term.formedReads] using ht'
  unfold typeFacts at hs
  split at hs
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;>
      exact names _ (by simp [Rel.reads, Term.reads, Term.norm, Term.normAt, Term.formedReads])
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst hs
    exact names _ (tag _ _ (by simp [Rel.reads, Term.reads, Term.norm, Term.normAt, Term.formedReads]))
  · cases hs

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
  unfold State.readVer
  simp only [hpath, hty, hver, Option.bind_some, pathTy]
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

theorem atomic_covers (hx : TransfersExtend) (laws : StateLaws σ) {st : State σ} (hw : st.WellFormed = true)
    {a a' : ArrivalAt σ} {v : SValuation} {root ver : String} {ty : σ.Ty} {site : String}
    (hform : (Act.atomic root ver ty site : Act σ).formedIn st = true) (hc : CoversUnder σ st a v)
    (hact : ActTaken σ st v a a' (.atomic root ver ty site)) :
    ∃ w, CoversUnder σ (st.perform (.atomic root ver ty site)) a' w ∧
      ActOutput st (.atomic root ver ty site) v w := by
  have hw' := ((hx σ (fun _ _ => false) laws).2.1 st _ hw hform).2
  obtain ⟨p, ⟨hp, happart⟩, hcontent, hent, htook, hplace, hstore, hconst, htaken, htyped, hhold⟩ := hact
  have hform' : (st.fresh ver && st.placementFresh root && !st.has (versionReadName ver []) &&
      (st.aliases.lookup (versionReadName ver [])).isNone &&
      (σ.carries ty).all fun c => (State.atomicInvariant? σ ty (versionReadName ver []) c).isSome) = true := hform
  simp only [Bool.and_eq_true] at hform'
  obtain ⟨⟨⟨⟨hver, hpl⟩, hread⟩, _⟩, _⟩ := hform'
  obtain ⟨hno, hnoEntry, hoff⟩ := placementFresh_parts hpl
  have hhas := not_has_of_fresh hver
  have hreadNew : st.has (versionReadName ver []) = false := by simpa using hread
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
      have hh := has_of_node hm
      rw [hmn, hhas] at hh
      cases hh
  have hreadInto := readInto_new (st := s1) (root := root) (ver := ver) (name := versionReadName ver []) (ty := ty)
    (k := .base) (setRoot_rootVer_self _ root ver) hs1form
    (by rw [hs1node]; exact addNode_node?_self st ver _ ty hhas) (fun _ h => by cases h) hsub1 hs1has
  let P : Fact → Prop := fun f => f.source = .type → ∀ y ∈ f.stated.names, y = versionReadName ver []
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
      exact AddsFacts.addFact s _ _ _ _ _ fun _ => typeFacts_names (mem_of_mem_zipIdx hxm)
    refine htypes.trans (AddsFacts.foldl _ _ ?_ _)
    intro s x _
    obtain ⟨c, i⟩ := x
    dsimp only
    split
    · exact AddsFacts.addRead s _ _ _ _ _ fun h => by cases h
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
    (readsKept_storeRoot hc happart hstore _) hsub hnew
    (by
      intro n hn
      rw [hnodes] at hn
      rcases List.mem_cons.1 hn with rfl | hn
      · rfl
      · rcases List.mem_cons.1 hn with rfl | hn
        · rfl
        · exact hoff n hn)
    hroots hjoins
    (by
      intro r hr
      rw [formal?_eq, formal?_eq, hknown, hnames, lookup_filter_ne root r hr])
    (by
      have hs0 : s0.formal? root = none := by
        rw [formal?_eq, show s0.known = s1.known from addNode_known s1 _ _ ty,
          show s0.names = s1.names from addNode_names s1 _ _ ty, ← formal?_eq]
        exact hs1form
      obtain ⟨fs, hfs⟩ := hadd.shape
      rw [hfs]
      exact hs0)
    hp hcontent htyped (has_new hnew hnoEntry)
    (by
      intro f hf
      rcases hadd.new f hf with hold | ⟨hall, hP⟩
      · exact Or.inl (by rw [← hs0facts]; exact hold)
      · refine Or.inr fun _ => ⟨fun _ => hhold f hf (by rw [← hs0facts]; exact hall), fun hsrc y hy _ => ?_⟩
        rw [hP hsrc y hy]
        refine (htaken { name := versionReadName ver [], kind := .val (.read ver []), ty } ?_ hreadNew).1
        rw [hnodes]
        exact List.mem_cons_self)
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
  · exact leave_covers hc hact

end StateProof

/-- A change of the store that keeps what a state's roots read keeps the
arrival covered, but for the roots left out. -/
theorem storeChangeKeepsCovered : StoreChangeKeepsCovered := StateProof.storeChange

end Kernel
