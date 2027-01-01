module

public import Whitefoot.StateTypes
public import Whitefoot.DescribeProof.OwnWriteTyped
public import Whitefoot.DescribeProof.HeldReferences.Given

/-!
# The references an act makes

A reference value that an act forms, of a root's path (`named_form`, `named_formRange`) or
of what another reference refers to (`named_refPart`, `named_slice`,
`named_entries`), selects one target and is settled, where the reference it is taken of is.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof
namespace HeldReferences

open StateProof StateProof.Growing StateProof.Extend StateProof.ValueActs ReferencesSelect ClauseReads

variable {σ : StateSetting}

/-! ## A run is formed where its array is -/

theorem word_there {s : Store} {b : Place} {i n : Nat} (h : wordAt s b i = some n) : (ownedAt s b).isSome = true := by
  obtain ⟨r, path⟩ := b
  obtain ⟨x, got⟩ : ∃ x, s.get? ⟨r, path ++ [i]⟩ = some (.owned x) := by
    unfold wordAt at h
    split at h
    · next e => exact ⟨_, e⟩
    · cases h
  cases path with
  | nil =>
    cases root : s.root? r with
    | none => simp [Store.get?, root] at got
    | some held =>
      cases held with
      | owned v => simp [ownedAt, Store.get?, root]
      | _ => simp [Store.get?, root] at got
  | cons j path =>
    cases root : s.root? r with
    | none => simp [Store.get?, root] at got
    | some held =>
      cases held with
      | owned v =>
        have at_ : v.at? ((j :: path) ++ [i]) = some x := by simpa [Store.get?, root] using got
        rw [rel_at?_append] at at_
        obtain ⟨c, hc, _⟩ := Option.bind_eq_some_iff.1 at_
        simp [ownedAt, Store.get?, root, hc]
      | _ => simp [Store.get?, root] at got

theorem descriptor_there {s : Store} {b : Place} {d : Nat × Nat × Nat} (h : descriptor s b = some d) :
    (ownedAt s b).isSome = true := by
  unfold descriptor at h
  split at h
  · next e _ _ => exact word_there e
  · cases h

/-- A selector that is no part of another run reads the words of the array it selects of. -/
theorem selection_there {tc : TypeCells σ.Ty} {s : Store} {b : Place} {ty : σ.Ty} {get : String → Option Held}
    {c : Capture} {g : Held} {keys : List Place} (parent : c.parent? = none) (h : selectionAt tc s b ty get c keys = some g) :
    (ownedAt s b).isSome = true := by
  unfold selectionAt at h
  split at h
  case h_2 => cases h
  next b' es sel =>
  cases c with
  | interval mode lo hi par =>
    cases par with
    | some _ => cases parent
    | none =>
      simp only [selectorPlaces] at sel
      obtain ⟨_, _, sel⟩ := Option.bind_eq_some_iff.1 sel
      obtain ⟨_, _, sel⟩ := Option.bind_eq_some_iff.1 sel
      obtain ⟨_, source, _⟩ := Option.bind_eq_some_iff.1 sel
      simp only [intervalSource] at source
      obtain ⟨_, _, source⟩ := Option.bind_eq_some_iff.1 source
      obtain ⟨_, words, _⟩ := Option.bind_eq_some_iff.1 source
      exact descriptor_there words
  | page i =>
    simp only [selectorPlaces] at sel
    obtain ⟨_, _, sel⟩ := Option.bind_eq_some_iff.1 sel
    obtain ⟨_, words, _⟩ := Option.bind_eq_some_iff.1 sel
    exact descriptor_there words
  | segment i =>
    simp only [selectorPlaces] at sel
    obtain ⟨_, _, sel⟩ := Option.bind_eq_some_iff.1 sel
    obtain ⟨_, _, sel⟩ := Option.bind_eq_some_iff.1 sel
    simp only [selStep] at sel
    split at sel
    · next words => exact descriptor_there words
    · cases sel
  | all =>
    simp only [selectorPlaces] at sel
    obtain ⟨_, _, sel⟩ := Option.bind_eq_some_iff.1 sel
    simp only [selStep] at sel
    obtain ⟨_, words, _⟩ := Option.map_eq_some_iff.1 sel
    exact descriptor_there words
  | plain => cases sel
  | formal _ => cases sel
  | saved _ => cases sel
  | element _ _ => cases sel
  | entries _ _ => cases parent

theorem slice_there {tc : TypeCells σ.Ty} {s : Store} {ty : Option σ.Ty} {mode : RangeMode} {get : String → Option Held}
    {parent lo hi : String} {g : Held} {p : Place} {ks : List Place} (h : runPartOf tc s ty mode get parent lo hi = some g)
    (ref : get parent = some (.ref p ks)) : (ownedAt s p).isSome = true := by
  unfold runPartOf at h
  obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.1 h
  obtain rfl := Option.some.inj (ref.symm.trans hc)
  dsimp only at h
  obtain ⟨t, _, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · next sel => exact selection_there rfl sel
  · cases h

/-! ## What a settled reference holds and the kind of its target -/

/-- A target that is no run's leads to one place. -/
theorem one_place {st : State σ} {v : SValuation} {s : Store} {tg : RefTarget} {g : Held} {ty : σ.Ty}
    (at_ : targetAt σ st v s tg g ty = true) (run : tg.capture.isRun = false) : ∃ q ks, g = .ref q ks := by
  cases g with
  | owned _ =>
    rw [target_refers] at at_
    cases at_
  | ref q ks => exact ⟨q, ks, rfl⟩
  | range b es ks =>
    have one := (targetAt_run at_).1
    rw [run] at one
    cases one

/-- A target that leads to a run is a run's. -/
theorem run_place {st : State σ} {v : SValuation} {s : Store} {tg : RefTarget} {b : RunBase} {es ks : List Place}
    {ty : σ.Ty} (at_ : targetAt σ st v s tg (.range b es ks) ty = true) : tg.capture.isRun = true :=
  (targetAt_run at_).1

theorem any_typed (laws : StateLaws σ) {o : Option σ.Ty} {ty ty' : σ.Ty}
    (h : (o.any fun s => (σ.referent ty).any (σ.sameTy s)) = true) (ref : σ.referent ty = some ty') : o = some ty' := by
  obtain ⟨s, eq, one⟩ := (Option.any_eq_true _ _).1 h
  rw [ref] at one
  have same : s = ty' := laws.same_ty _ _ one
  rw [eq, same]

/-- What is settled among the places steps lead to from those that steps lead to is so
among the latter. -/
theorem settled_once {st : State σ} {v : SValuation} {s : Store} {A : Place → σ.Ty → Prop} {tg : RefTarget} {h : Held}
    {ty : σ.Ty} (was : Settled σ st v s (Reached σ s (Reached σ s A)) tg h ty) : Settled σ st v s (Reached σ s A) tg h ty :=
  settled_more (fun _ _ => reached_again) (fun _ _ at_ => reached_mem (reached_mem at_)) was

/-- The target a reference selects, where the state has the reference and each path gives
it a known place. -/
theorem tracked_target {st : State σ} (wf : st.WellFormed = true) {v : SValuation} {s : Store} {A : Place → σ.Ty → Prop}
    {ref : String} (isRef : st.readsVal ref = true) (known : st.placesKnown ref = true)
    (made : Tracked σ st v s A (st.canon ref)) {g : Held} {tr ty : σ.Ty}
    (content : contentIn (evalAll σ v st) (st.canon ref) = some g) (typed : st.tyOf (st.canon ref) = some tr)
    (refers : σ.referent tr = some ty) : ∃ tg ∈ st.targetsOf st.nodes.length ref,
      (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [tg] ∧ Settled σ st v s A tg g ty := by
  have canon : st.canon (st.canon ref) = st.canon ref := canon_of_has wf (has_of_isVal isRef)
  have known' : st.placesKnown (st.canon ref) = true := by
    unfold State.placesKnown
    rw [known_canon st _ canon]
    exact known
  obtain ⟨tg, one, settled⟩ := made g tr ty content typed refers known'
  rw [targetsOf_canon _ canon] at one
  exact ⟨tg, (List.mem_filter.1 (by rw [one]; exact List.mem_cons_self :
    tg ∈ (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)))).1, one, settled⟩

/-! ## A reference formed of a root's path -/

/-- A direct path through a formal uses the parameter's entry version.
Its referent type is the type of the synthetic root. -/
def FormalTypes (S : State σ) : Prop :=
  ∀ r ver d ty, S.rootVer r = some ver → S.formal? r = some d → S.tyOf ver = some ty →
    S.rootVer d.parameter = some (entryVerName d.parameter) →
    S.placesKnown (entryVerName d.parameter) = true ∧
      (S.tyOf (entryVerName d.parameter)).bind σ.referent = some ty

theorem typed_capture {S : State σ} (wf : S.WellFormed = true) {u : SValuation} {a : ArrivalAt σ}
    (cover : CoversUnder σ S a u) {A : Place → σ.Ty → Prop} {tr : String → Prop} (al : AliveWith σ S u a A tr)
    (params : FormalTypes S) (was : TypedAt S u a) {root ver : String} {ty : σ.Ty} {d : FormalReads}
    (hr : S.rootVer root = some ver) (formal : S.formal? root = some d) (ht : S.tyOf ver = some ty)
    (valid : formalValid S a root = true) (kept : S.passedKept root = true) :
    ∃ g, a.capture d = some g ∧ ReferentThere σ a.store ty g := by
  unfold State.passedKept at kept
  rw [formal] at kept
  have entered : S.rootVer d.parameter = some (entryVerName d.parameter) := beq_iff_eq.1 kept
  obtain ⟨known, type⟩ := params root ver d ty hr formal ht entered
  obtain ⟨t, typed, ref⟩ := Option.bind_eq_some_iff.1 type
  unfold formalValid at valid
  rw [formal] at valid
  obtain ⟨p, at_, still⟩ := (Option.any_eq_true _ _).1 valid
  obtain ⟨_, g, _, _, _, content, _⟩ := formal_captured cover (mem_of_lookup _ hr) formal
  have mem := mem_of_lookup _ entered
  refine ⟨g, ?_, was d.parameter _ p g t ty mem at_ still content typed ref known⟩
  unfold ArrivalAt.capture
  rw [at_]
  exact ((ordinary_held cover mem (al.own root d formal).1 at_).2 (has_of_isVer (wf_rootVer wf _ mem))).trans content

theorem typed_selection (laws : StateLaws σ) {s : Store} {idx : String → Option Int} {g : Held}
    {base ty : σ.Ty} {path : SPath} {p : Place} (ks : List Place)
    (sel : selectedPlace σ s idx base g path = some p) (typed : pathTy σ base path = some ty)
    (there : ReferentThere σ s base g) : ReferentThere σ s ty (.ref p ks) := by
  obtain ⟨_, _, _, _, _, _, found, x, get, ok⟩ := OwnWriteTyped.selected_led laws sel there
  obtain rfl := Option.some.inj (found.symm.trans typed)
  exact ⟨x, get, ok⟩

theorem named_form (laws : StateLaws σ) {S : State σ} (wS : S.WellFormed = true) {name root : String} {path : SPath}
    {t : σ.Ty} {extent : Option Term} (formed : (Act.form name root path t extent : Act σ).formedIn S = true)
    {u w : SValuation} {a b : ArrivalAt σ} (cover : CoversUnder σ S a u) {A : Place → σ.Ty → Prop} {tr : String → Prop} (al : AliveWith σ S u a A tr)
    (taken : ActTaken σ S u a b (.form name root path t extent)) (output : ActOutput S (.form name root path t extent) u w)
    (coverT : CoversUnder σ (S.perform (.form name root path t extent)) b w) :
    Follows σ (S.perform (.form name root path t extent)) w a.store (Reached σ a.store A)
      ((S.perform (.form name root path t extent)).canon name) ∧
    (FormalTypes S ∧ TypedAt S u a →
      TypedName (S.perform (.form name root path t extent)) w a.store ((S.perform (.form name root path t extent)).canon name)) := by
  have wf := wellFormed_iff.1 wS
  have formed' := formed
  simp only [Act.formedIn, Bool.and_eq_true] at formed'
  obtain ⟨⟨fresh, pathOk⟩, reads, kept⟩ := formed'
  obtain ⟨sub, ver, nm, k, baseTy, s, target, hr, hnode, hs, refers, same⟩ := referencePath_spec pathOk
  obtain rfl := laws.same_ty _ _ same
  have hty : S.tyOf ver = some baseTy := tyOf_of_node? hnode
  have typed : pathTy σ baseTy (path.canonical S.canon) = some s := by rw [pathTy_canonical]; exact hs
  obtain ⟨_, _, valid, extent_, _, _, _, counted⟩ := id taken
  obtain ⟨p, parent, stand, at_, spots, leads⟩ := root_spots wS cover al hr hty valid kept
  have added := formRef_added laws wf (fresh_name fresh) pathOk (extent := extent) (fun e eq => by
    subst eq
    exact termReads_ok reads) hr
  have node := added.2.1.adds.nodes _ (by
    rw [addValue_new_nodes _ _ _ _ (fresh_name fresh).new]
    exact List.mem_cons_self : (⟨name, .val (.ref [⟨[], root, ver, path.canonical S.canon, .plain, S.projectionOf root, none, false, false⟩]),
      t⟩ : SNode σ) ∈ _)
  refine made_with (FormalTypes S ∧ TypedAt S u a) laws wS formed rfl cover taken taken.2.1 output coverT
    (fresh_name fresh).new node (fun x hx => ?_)
    (tg := ⟨[], root, ver, path.canonical S.canon, .plain, S.projectionOf root, none, false, false⟩) rfl fun h ty given ref => ?_
  · rw [List.mem_singleton.1 hx]
    exact rootTarget_ok (selector := .plain) wf hr sub rfl
  · obtain rfl := Option.some.inj (refers.symm.trans ref)
    cases formal : S.formal? root with
    | none =>
      have proj : S.projectionOf root = none := by
        unfold State.projectionOf
        rw [formal]
        rfl
      obtain ⟨q, ks, rfl, ⟨x, get⟩, sel⟩ := given_ordinary cover rfl formal proj hr at_ hty given
      rcases stand.kind with ⟨_, ks', rfl⟩ | ⟨c, _, _, _, some_, _⟩
      · refine ⟨root_settled laws ks stand hr (root_isVer wf hr) hty spots rfl rfl typed (sel ks') counted rfl, fun _ => ?_⟩
        exact typed_selection laws ks (sel ks') typed
          ⟨x, ownedAt_some get, OwnWriteTyped.held_typed cover (mem_of_lookup _ hr) formal at_ hty _ get⟩
      · rw [proj] at some_
        cases some_
    | some d =>
      have isFormal : (S.formal? root).isSome = true := by rw [formal]; rfl
      obtain ⟨q, under, form⟩ : ∃ q, placeUnder σ S u root path = some q ∧ formalPlace σ S u a root path = some q := by
        cases extent with
        | none =>
          have both : (leadsAlike σ S u a root path &&
            ((S.formal? root).isNone || (placeUnder σ S u root path).isSome)) = true := extent_
          rw [Bool.and_eq_true, formal] at both
          obtain ⟨alike, there⟩ := both
          have there : (placeUnder σ S u root path).isSome = true := by simpa using there
          have alike : placeUnder σ S u root path = formalPlace σ S u a root path := by
            unfold leadsAlike at alike
            rw [formal] at alike
            simpa using alike
          obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 there
          exact ⟨q, hq, alike.symm.trans hq⟩
        | some e =>
          obtain ⟨_, q, _, _, _, under, form, _⟩ := extentAt_spec extent_
          exact ⟨q, under, form isFormal⟩
      obtain ⟨ks, rfl⟩ := given_place (t := ⟨[], root, ver, path.canonical S.canon, .plain, S.projectionOf root, none, false, false⟩) wS rfl rfl hr
        under given
      refine ⟨root_settled laws ks stand hr (root_isVer wf hr) hty spots rfl rfl typed
        ((leads isFormal path).symm.trans form) counted rfl, ?_⟩
      rintro ⟨params, was⟩
      obtain ⟨g, captured, there⟩ := typed_capture wS cover al params was hr formal hty valid kept
      simp [formalPlace, formal, hr, hty, captured] at form
      exact typed_selection laws ks form typed there

/-! ## A reference to a part of what another refers to -/

theorem entries_path {ty : σ.Ty} {path : SPath} (h : σ.entriesLength ty path = true) :
    path = [.field "len"] ∧ ∃ el, σ.entryElement ty = some el := by
  unfold StateSetting.entriesLength at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact ⟨eq_of_beq h.2, Option.isSome_iff_exists.1 h.1.1⟩

/-- A path that leads to a place of the store is no length of selected entries, for a
type of them has no field. -/
theorem selected_ordinary (laws : StateLaws σ) {s : Store} {idx : String → Option Int} {ty : σ.Ty} {g : Held}
    {path : SPath} {p : Place} (sel : selectedPlace σ s idx ty g path = some p) : σ.entriesLength ty path = false := by
  cases h : σ.entriesLength ty path with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨rfl, el, view⟩ := entries_path h
    unfold selectedPlace at sel
    cases g with
    | owned _ => exact nomatch (show (none : Option Place) = some p from sel)
    | range _ _ _ => exact nomatch (show (none : Option Place) = some p from sel)
    | ref q ks =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at sel
      obtain ⟨w, _, sel⟩ := Option.bind_eq_some_iff.1 sel
      obtain ⟨⟨r, t⟩, walk, _⟩ := Option.bind_eq_some_iff.1 sel
      have typed := Writes.walk_type walk
      rw [pathTy, laws.entries_no_field ty el "len" view] at typed
      cases typed

/-- The same of the path as written, whose subscripts have other names. -/
theorem selected_written (laws : StateLaws σ) {s : Store} {idx : String → Option Int} {ty : σ.Ty} {g : Held}
    {path : SPath} {f : String → String} {p : Place} (sel : selectedPlace σ s idx ty g (path.canonical f) = some p) :
    σ.entriesLength ty path = false := by
  cases h : σ.entriesLength ty path with
  | false => rfl
  | true =>
    obtain ⟨rfl, _⟩ := entries_path h
    exact h.symm.trans (selected_ordinary laws sel)

/-- The same of two paths, one after the other. -/
theorem selected_joined (laws : StateLaws σ) {s : Store} {idx : String → Option Int} {base ty : σ.Ty} {g g' : Held}
    {way path : SPath} {f : String → String} {p q : Place} (first : selectedPlace σ s idx base g way = some q)
    (typed : pathTy σ base way = some ty) (sel : selectedPlace σ s idx ty g' (path.canonical f) = some p) :
    σ.entriesLength base (way ++ path) = false := by
  cases way with
  | nil =>
    obtain rfl : base = ty := Option.some.inj typed
    exact selected_written laws sel
  | cons step rest =>
    cases h : σ.entriesLength base (step :: rest ++ path) with
    | false => rfl
    | true =>
      obtain ⟨only, _⟩ := entries_path h
      have only : step :: (rest ++ path) = [.field "len"] := only
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 (List.cons.inj only).2
      exact h.symm.trans (selected_ordinary laws first)

/-- The type of a place below an element, where the path is no length of selected entries. -/
theorem element_typed {S : State σ} {ver par : String} {way : SPath} {tg : RefTarget} {base : σ.Ty} {F : σ.Ty → Bool}
    (h : (S.placeTy ver tg).any F = true) (cap : tg.capture = .element par way)
    (source : (S.tyOf par).bind σ.referent = some base) (ordinary : σ.entriesLength base way = false) :
    (pathTy σ base way).any F = true := by
  unfold State.placeTy at h
  rw [cap] at h
  dsimp only at h
  rw [source, Option.bind_some, ordinary] at h
  exact h

theorem named_refPart_at (laws : StateLaws σ) {S : State σ} (wS : S.WellFormed = true) {name ref : String} {path : SPath}
    {t : σ.Ty} (formed : (Act.refPart name ref path t : Act σ).formedIn S = true)
    {u w : SValuation} {a b : ArrivalAt σ} (cover : CoversUnder σ S a u) {A : Place → σ.Ty → Prop} (taken : ActTaken σ S u a b (.refPart name ref path t))
    (output : ActOutput S (.refPart name ref path t) u w)
    (coverT : CoversUnder σ (S.perform (.refPart name ref path t)) b w) (made : Tracked σ S u a.store A (S.canon ref))
    (resolved : ∃ tg p, (S.targetsOf S.nodes.length ref).filter (RefTarget.selected u (evalAll σ u S)) = [tg] ∧
      throughPlace σ S u a.store ref tg path = some p) :
    Follows σ (S.perform (.refPart name ref path t)) w a.store (Reached σ a.store A)
      ((S.perform (.refPart name ref path t)).canon name) ∧
    (TypedName S u a.store (S.canon ref) →
      TypedName (S.perform (.refPart name ref path t)) w a.store ((S.perform (.refPart name ref path t)).canon name)) := by
  have wf := wellFormed_iff.1 wS
  have formed' := formed
  simp only [Act.formedIn, Bool.and_eq_true] at formed'
  obtain ⟨⟨⟨⟨⟨fresh, isRef⟩, sub⟩, _⟩, known⟩, each⟩ := formed'
  obtain ⟨_, _, _, tg, p, one, place, _, _, counted⟩ := id taken
  have canon : S.canon (S.canon ref) = S.canon ref := canon_of_has wS (has_of_isVal isRef)
  obtain ⟨other, q, chosen, through⟩ := resolved
  obtain rfl := List.singleton_inj.mp (one.symm.trans chosen)
  have read : throughReadPlace σ S u a.store ref tg path = some q := by simp [throughReadPlace, through]
  obtain rfl := Option.some.inj (place.symm.trans read)
  obtain ⟨g, tr, ty0, content, typed0, refers, sel⟩ := through_parts through
  have part_ : (tg.capture.isRun && ((S.tyOf (S.canon ref)).bind σ.referent).any fun ty =>
      σ.entriesLength ty (path.canonical S.canon)) = false := by
    simp [typed0, refers, selected_ordinary laws sel]
  obtain ⟨tg', mem, one', settled⟩ := tracked_target wS isRef known made content typed0 refers
  obtain rfl : tg = tg' := (List.cons.inj (one.symm.trans one')).1
  have okt := targetsOf_ok wf S.nodes.length ref tg mem
  have formedOne := List.all_eq_true.1 each tg mem
  rw [Bool.and_eq_true] at formedOne
  -- The part is formed of the path as written, and the state keeps the path's canonical names.
  obtain ⟨raw, isRaw, placed⟩ := (Option.any_eq_true _ _).1 formedOne.2
  unfold State.partTarget at isRaw
  obtain ⟨_, hrRaw, eqRaw⟩ := Option.map_eq_some_iff.1 isRaw
  obtain ⟨part, isPart⟩ : ∃ part, S.partTarget (S.canon ref) (path.canonical S.canon) tg = some part := by
    unfold State.partTarget
    rw [hrRaw]
    exact ⟨_, rfl⟩
  have changed : ∀ x ∈ S.targetsOf S.nodes.length ref, ∀ y, S.partTarget (S.canon ref) (path.canonical S.canon) x = some y →
      y.selected u (evalAll σ u S) = x.selected u (evalAll σ u S) := by
    intro x _ y e
    unfold State.partTarget at e
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e
    split <;> rfl
  have node : (⟨name, .val (.ref ((S.targetsOf S.nodes.length ref).filterMap
      (S.partTarget (S.canon ref) (path.canonical S.canon)))), t⟩ : SNode σ) ∈ (S.perform (.refPart name ref path t)).nodes := by
    show _ ∈ (S.addValue name (.ref ((S.targetsOf S.nodes.length ref).filterMap
      (S.partTarget (S.canon ref) (path.canonical S.canon)))) t).nodes
    rw [addValue_new_nodes _ _ _ _ (fresh_name fresh).new]
    exact List.mem_cons_self
  have partThere : ∀ ty, pathTy σ ty0 (path.canonical S.canon) = some ty → ∀ ks,
      TypedName S u a.store (S.canon ref) → ReferentThere σ a.store ty (.ref p ks) := by
    intro ty pathType ks parent
    have known' : S.placesKnown (S.canon ref) = true := by
      unfold State.placesKnown
      rw [known_canon S _ canon]
      exact known
    exact typed_selection laws ks sel pathType (parent g tr ty0 content typed0 refers known')
  refine made_with (TypedName S u a.store (S.canon ref)) laws wS formed rfl cover taken taken.2.1 output coverT
    (fresh_name fresh).new node (partTarget_ok wf isRef sub) (tg := part) ?_
    fun h ty given ref' => ?_
  · rw [filter_changed changed, one, List.filterMap_cons_some isPart]
    rfl
  · have at_ := Writes.throughPlace_at through
    obtain ⟨p0, ver0, baseTy, parent, _, hr0, _, hty0, _, way⟩ := targetAt_open settled.at_ settled.fixed.noLength
    unfold State.partTarget at isPart
    obtain ⟨ver, hr, eq⟩ := Option.map_eq_some_iff.1 isPart
    obtain rfl := Option.some.inj (hr0.symm.trans hr)
    have noLength : ((tg.entriesLength && (path.canonical S.canon).isEmpty) || tg.capture.isRun &&
        ((S.tyOf (S.canon ref)).bind σ.referent).any fun ty => σ.entriesLength ty (path.canonical S.canon)) = false := by
      simp only [part_, settled.fixed.noLength, Bool.false_and, Bool.or_false]
    cases cap : tg.capture with
    | plain =>
      rw [cap] at eq eqRaw
      dsimp only at eq eqRaw
      subst eq eqRaw
      obtain ⟨q0, ks0, rfl⟩ := one_place settled.at_ (by rw [cap]; rfl)
      have own : tg.projection = S.projectionOf tg.root := by
        rcases settled.fixed.proj with ⟨⟨m, formal⟩, _⟩ | own
        · rw [cap] at formal
          cases formal
        · exact own
      have at_ : placeAtPath σ S u tg.root (tg.path ++ path.canonical S.canon) = some p := by
        rcases at_ with ⟨_, at_⟩ | ⟨ne, _⟩
        · exact at_
        · rw [cap] at ne
          cases ne
      have typedMore : pathTy σ ty0 (path.canonical S.canon) = some ty := by
        rw [pathTy_canonical]
        have ok : S.referencePath tg.root (tg.path ++ path) t = true := by
          unfold State.placeFormed at placed
          dsimp only at placed
          exact placed
        obtain ⟨_, ver1, _, _, base1, s, target, hr1, hnode, hs, hreferent, same⟩ := referencePath_spec ok
        obtain rfl := Option.some.inj (hr.symm.trans hr1)
        obtain rfl := Option.some.inj (hty0.symm.trans (tyOf_of_node? hnode))
        obtain rfl := laws.same_ty _ _ same
        obtain rfl := Option.some.inj (hreferent.symm.trans ref')
        rcases way with ⟨_, typed1, _⟩ | ⟨saved, _⟩ | ⟨_, _, _, _, elem, _⟩
        · rw [RootTypes.pathTy_append, sameTy_some laws typed1] at hs
          exact hs
        · rw [cap] at saved
          cases saved
        · rw [cap] at elem
          cases elem
      obtain ⟨ks, rfl⟩ := given_place
        (t := { tg with ver := ver0, path := tg.path ++ path.canonical S.canon, capture := .plain }) wS rfl own hr at_ given
      exact ⟨extended_settled laws cover ks settled typedMore sel rfl rfl (.inl ⟨cap, rfl, rfl⟩) counted
        settled.fixed.noLength rfl, partThere ty typedMore ks⟩
    | element par below =>
      rw [cap] at eq eqRaw
      dsimp only at eq eqRaw
      subst eq eqRaw
      obtain ⟨q0, ks0, rfl⟩ := one_place settled.at_ (by rw [cap]; rfl)
      have own : tg.projection = S.projectionOf tg.root := by
        rcases settled.fixed.proj with ⟨⟨m, formal⟩, _⟩ | own
        · rw [cap] at formal
          cases formal
        · exact own
      obtain ⟨r, at_⟩ : ∃ r, rangeAddress σ S u (S.rangeSource tg.root par) (below ++ path.canonical S.canon) = some (p, r) := by
        rcases at_ with ⟨plain, _⟩ | ⟨_, _, r, at_⟩
        · rw [cap] at plain
          cases plain
        · rw [cap] at at_
          exact ⟨r, at_⟩
      have hasPar : S.has par = true := okt.operands par (by
        unfold RefTarget.operands
        rw [cap]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)))
      have typedMore : pathTy σ ty0 (path.canonical S.canon) = some ty := by
        rw [pathTy_canonical]
        unfold State.placeFormed at placed
        dsimp only at placed
        rw [Bool.and_eq_true] at placed
        rcases way with ⟨plain, _⟩ | ⟨saved, _⟩ | ⟨par', way', sourceTy, g', elem, hrt, _, typed1, first, _⟩
        · rw [cap] at plain
          cases plain
        · rw [cap] at saved
          cases saved
        · rw [cap] at elem
          obtain ⟨rfl, rfl⟩ := Capture.element.inj elem
          have typed1 := sameTy_some laws typed1
          have full := any_typed laws (element_typed placed.2 rfl hrt (selected_joined laws first typed1 sel)) ref'
          rw [RootTypes.pathTy_append, typed1] at full
          exact full
      obtain ⟨ks, rfl⟩ := given_part
        (t := { tg with ver := ver0, capture := .element par (below ++ path.canonical S.canon) }) rfl own hr
        (canon_of_has wS hasPar) at_ given
      exact ⟨extended_settled laws cover ks settled typedMore sel rfl rfl (.inr ⟨par, below, cap, rfl, rfl⟩) counted
        settled.fixed.noLength rfl,
        partThere ty typedMore ks⟩
    | _ =>
      rw [cap] at eq eqRaw noLength
      dsimp only at eq eqRaw
      subst eq eqRaw
      obtain ⟨r, at_⟩ : ∃ r, rangeAddress σ S u (S.rangeSource tg.root (S.canon ref)) (path.canonical S.canon) = some (p, r) := by
        rcases at_ with ⟨plain, _⟩ | ⟨_, _, r, at_⟩
        · rw [cap] at plain
          simp at plain
        · rw [cap] at at_
          exact ⟨r, at_⟩
      have source : (S.tyOf (S.canon ref)).bind σ.referent = some ty0 := by rw [typed0, Option.bind_some, refers]
      have typedMore : pathTy σ ty0 (path.canonical S.canon) = some ty := by
        rw [pathTy_canonical]
        unfold State.placeFormed at placed
        dsimp only at placed
        rw [Bool.and_eq_true] at placed
        exact any_typed laws (element_typed placed.2 rfl source (selected_written laws sel)) ref'
      obtain ⟨ks, rfl⟩ := given_part
        (t := { tg with
          ver := ver0, capture := .element (S.canon ref) (path.canonical S.canon), projection := S.projectionOf tg.root,
          entriesLength := _ })
        rfl rfl hr canon at_ given
      exact ⟨part_settled laws cover ks settled typedMore sel source content (by rw [cap]; nofun) (by rw [cap]; nofun)
        rfl rfl rfl rfl noLength rfl, partThere ty typedMore ks⟩

theorem named_refPart (laws : StateLaws σ) {S : State σ} (wS : S.WellFormed = true) {name ref : String} {path : SPath}
    {t : σ.Ty} (formed : (Act.refPart name ref path t : Act σ).formedIn S = true) (ordinary : PartOrdinary S ref path)
    {u w : SValuation} {a b : ArrivalAt σ} (cover : CoversUnder σ S a u) {A : Place → σ.Ty → Prop} (taken : ActTaken σ S u a b (.refPart name ref path t))
    (output : ActOutput S (.refPart name ref path t) u w)
    (coverT : CoversUnder σ (S.perform (.refPart name ref path t)) b w) (made : Tracked σ S u a.store A (S.canon ref)) :
    Follows σ (S.perform (.refPart name ref path t)) w a.store (Reached σ a.store A)
      ((S.perform (.refPart name ref path t)).canon name) ∧
    (TypedName S u a.store (S.canon ref) →
      TypedName (S.perform (.refPart name ref path t)) w a.store ((S.perform (.refPart name ref path t)).canon name)) := by
  refine named_refPart_at laws wS formed cover taken output coverT made ?_
  have formed' := formed
  simp only [Act.formedIn, Bool.and_eq_true] at formed'
  obtain ⟨⟨⟨⟨⟨fresh, isRef⟩, sub⟩, _⟩, known⟩, each⟩ := formed'
  obtain ⟨_, _, _, tg, p, one, place, _, _, counted⟩ := id taken
  have canon : S.canon (S.canon ref) = S.canon ref := canon_of_has wS (has_of_isVal isRef)
  have among : tg ∈ S.targetsOf S.nodes.length ref :=
    (List.mem_filter.1 (show tg ∈ (S.targetsOf S.nodes.length ref).filter (RefTarget.selected u (evalAll σ u S)) by
      rw [one]; exact List.mem_cons_self)).1
  obtain ⟨writable, part_⟩ := ordinary tg among
  -- No path to a run's length being asked, the place is one a write would have.
  have through := readPlace_through canon writable part_ (fun run empty => by
    have starts := (Bool.and_eq_true_iff.1 (List.all_eq_true.1 each tg among)).1
    subst empty
    rw [run] at starts
    cases ty_ : (S.tyOf (S.canon ref)).bind σ.referent <;>
      simp [ty_, State.offsetHeld, State.startsAtOffset, StateSetting.entriesLength] at starts) place
  exact ⟨tg, p, one, through⟩

/-! ## A run of what a reference refers to -/

theorem named_slice (laws : StateLaws σ) {S : State σ} (wS : S.WellFormed = true) {name len ref lo hi : String}
    {mode : RangeMode} {t : σ.Ty} {e : Term} (formed : (Act.slice name len ref mode lo hi t e : Act σ).formedIn S = true)
    {u w : SValuation} {a b : ArrivalAt σ} (cover : CoversUnder σ S a u) {A : Place → σ.Ty → Prop}
    (taken : ActTaken σ S u a b (.slice name len ref mode lo hi t e))
    (output : ActOutput S (.slice name len ref mode lo hi t e) u w)
    (coverT : CoversUnder σ (S.perform (.slice name len ref mode lo hi t e)) b w)
    (made : Tracked σ S u a.store A (S.canon ref)) :
    Follows σ (S.perform (.slice name len ref mode lo hi t e)) w a.store (Reached σ a.store A)
      ((S.perform (.slice name len ref mode lo hi t e)).canon name) := by
  have wf := wellFormed_iff.1 wS
  have formed' := formed
  simp only [Act.formedIn, Bool.and_eq_true] at formed'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨fresh, _⟩, ne⟩, isRef⟩, ends⟩, _⟩, some_⟩, known⟩, each⟩ := formed'
  have isLo : S.readsVal lo = true := List.all_eq_true.1 ends lo List.mem_cons_self
  have isHi : S.readsVal hi = true := List.all_eq_true.1 ends hi (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨_, _, sliced, slots⟩ := id taken
  obtain ⟨target, tc, b0, es, ks, refers, cells, run, apart, own⟩ : ∃ target tc b0 es ks, σ.referent t = some target ∧
      σ.rangeCells = some tc ∧ runPartOf tc a.store ((S.tyOf (S.canon ref)).bind σ.referent) mode
        (contentIn (evalAll σ u S)) (S.canon ref) (S.canon lo) (S.canon hi) = some (.range b0 es ks) ∧
      placesApart es = true ∧ u.own name = some (.range b0 es ks) := by
    unfold sliceAt at sliced
    dsimp only at sliced
    split at sliced
    · next target b0 es ks refers run =>
      obtain ⟨tc, cells, run⟩ := Option.bind_eq_some_iff.1 run
      simp only [Bool.and_eq_true] at sliced
      have captured := sliced.1.1.2
      simp only [captureTyped, Bool.and_eq_true] at captured
      exact ⟨target, tc, b0, es, ks, refers, cells, run, captured.1.1.2, sameHeld_eq sliced.1.2⟩
    · cases sliced
  -- The reference the run is taken of, with its type.
  have formedOne : ∀ x ∈ S.targetsOf S.nodes.length ref, S.sliceFormed ref mode t x = true := fun x mem => by
    have one := List.all_eq_true.1 each x mem
    rw [Bool.and_eq_true] at one
    exact one.1
  have typedRun : ∀ x ∈ S.targetsOf S.nodes.length ref, x.capture.isRun = true → S.tyOf (S.canon ref) = some t := by
    intro x mem isRun
    have one := formedOne x mem
    unfold Capture.isRun at isRun
    obtain ⟨m, eq⟩ := Option.isSome_iff_exists.1 isRun
    unfold State.sliceFormed at one
    rw [eq] at one
    dsimp only at one
    rw [Bool.and_eq_true] at one
    exact sameTy_some laws one.2
  obtain ⟨tr, ty0, typed0, refers0⟩ : ∃ tr ty0, S.tyOf (S.canon ref) = some tr ∧ σ.referent tr = some ty0 := by
    cases list : S.targetsOf S.nodes.length ref with
    | nil =>
      rw [list] at some_
      cases some_
    | cons x rest =>
      have mem : x ∈ S.targetsOf S.nodes.length ref := by rw [list]; exact List.mem_cons_self
      cases isRun : x.capture.isRun with
      | true => exact ⟨t, target, typedRun x mem isRun, refers⟩
      | false =>
        have one := formedOne x mem
        have none_ : x.capture.mode? = none := by
          cases m : x.capture.mode? with
          | none => rfl
          | some _ =>
            unfold Capture.isRun at isRun
            rw [m] at isRun
            cases isRun
        unfold State.sliceFormed at one
        rw [none_] at one
        dsimp only at one
        obtain ⟨ty0, eq, _⟩ := (Option.any_eq_true _ _).1 one
        obtain ⟨tr, typed, ref'⟩ := Option.bind_eq_some_iff.1 eq
        exact ⟨tr, ty0, typed, ref'⟩
  obtain ⟨b1, es1, ks1, l, h1, eqRun, _, _, _, _, from_⟩ := runPartOf_parts laws cells run
  obtain ⟨rfl, rfl, rfl⟩ := Held.range.inj eqRun
  obtain ⟨g, content⟩ : ∃ g, contentIn (evalAll σ u S) (S.canon ref) = some g := by
    rcases from_ with ⟨_, _, content, _⟩ | ⟨content, _⟩ <;> exact ⟨_, content⟩
  obtain ⟨tg, mem, one, settled⟩ := tracked_target wS isRef known made content typed0 refers0
  have changed : ∀ x ∈ S.targetsOf S.nodes.length ref, ∀ y,
      S.sliceTarget (S.canon ref) mode (S.canon lo) (S.canon hi) x = some y →
      y.selected u (evalAll σ u S) = x.selected u (evalAll σ u S) := by
    intro x _ y e
    unfold State.sliceTarget at e
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e
    rfl
  obtain ⟨p0, ver, baseTy, parent, _, hr, _, _, _, _⟩ := targetAt_open settled.at_ settled.fixed.noLength
  have isSlice : S.sliceTarget (S.canon ref) mode (S.canon lo) (S.canon hi) tg = some { tg with
      ver, capture := .interval mode (S.canon lo) (S.canon hi) (some (S.canon ref)), projection := S.projectionOf tg.root } := by
    unfold State.sliceTarget
    rw [hr]
    rfl
  have node : (S.perform (.slice name len ref mode lo hi t e)).node? name = some ⟨name, .val (.ref
      ((S.targetsOf S.nodes.length ref).filterMap (S.sliceTarget (S.canon ref) mode (S.canon lo) (S.canon hi)))), t⟩ :=
    RootTypes.node_formed (fresh_name fresh) (bne_iff_ne.1 ne) _ _ _ _ _ _ _ _
  refine made_quiet laws wS formed rfl cover taken taken.2.1 output coverT
    (fresh_name fresh).new (node?_mem node).1 (sliceTarget_ok wf isRef isLo isHi)
    (tg := { tg with
      ver, capture := .interval mode (S.canon lo) (S.canon hi) (some (S.canon ref)), projection := S.projectionOf tg.root })
    ?_ fun h ty given ref' => ?_
  · rw [filter_changed changed, one, List.filterMap_cons_some isSlice]
    rfl
  · obtain rfl := given_run rfl own given
    obtain rfl := Option.some.inj (refers.symm.trans ref')
    rcases from_ with ⟨_, es', content', baseEq, _, some'⟩ | ⟨content', _⟩
    · obtain rfl := Option.some.inj (content.symm.trans content')
      have same := typedRun tg mem (run_place settled.at_)
      obtain rfl := Option.some.inj (typed0.symm.trans same)
      obtain rfl := Option.some.inj (refers0.symm.trans refers)
      exact shorter_settled ks baseEq settled (by rw [some']; exact (List.take_sublist _ _).trans (List.drop_sublist _ _)) apart rfl rfl
        rfl rfl settled.fixed.noLength
    · obtain rfl := Option.some.inj (content.symm.trans content')
      obtain ⟨⟨ty1, el, b2, es2, ks2, eq1, elem0, elem, own', below⟩, _⟩ := slots fun _ _ _ eq => by
        rw [content'] at eq
        cases eq
      obtain ⟨rfl, rfl, rfl⟩ := Held.range.inj (Option.some.inj (own.symm.trans own'))
      rw [typed0, Option.bind_some, refers0] at eq1
      obtain rfl := Option.some.inj eq1
      rw [Option.bind_some, refers, Option.bind_some] at elem
      exact run_settled laws cover ks settled elem0 elem below apart (slice_there run content') rfl rfl rfl (fun _ _ => nofun)
        (.inl fun _ _ over => over) rfl settled.fixed.noLength

/-! ## The entries of a map a reference refers to -/

/-- What the formation of selected entries says of the map, of its entries and of the run. -/
theorem entries_parts (laws : StateLaws σ) {S : State σ} {name len map set : String} {t : σ.Ty} {e : Term}
    (formed : (Act.entries name len map set t e : Act σ).formedIn S = true) {u : SValuation} {a b : ArrivalAt σ}
    (taken : ActTaken σ S u a b (.entries name len map set t e)) :
    ∃ tr ty0 target el p ms q ss, ∃ keys : Prelude.KeySet, S.tyOf (S.canon map) = some tr ∧
      σ.referent tr = some ty0 ∧ σ.referent t = some target ∧ σ.entry ty0 = some el ∧ σ.element target = some el ∧
      σ.slotsPath ty0 = [Layout.slots] ∧ contentIn (evalAll σ u S) (S.canon map) = some (.ref p ms) ∧
      u.own name = some (.range p.keyedBase (keys.keys.map p.entry) (ms ++ ss ++ [q])) ∧
      placesApart (keys.keys.map p.entry) = true ∧ entryTy σ ty0 = some el := by
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  obtain ⟨⟨_, _, types⟩, _⟩ := formed
  unfold State.entriesFormed at types
  obtain ⟨tc, cells, types⟩ := (Option.any_eq_true _ _).1 types
  obtain ⟨ty0, type0, types⟩ := (Option.any_eq_true _ _).1 (Bool.and_eq_true_iff.1 types).2
  obtain ⟨keyed, types⟩ := Bool.and_eq_true_iff.1 types
  obtain ⟨el, elemMap, types⟩ := (Option.any_eq_true _ _).1 types
  obtain ⟨el', viewed, same⟩ := (Option.any_eq_true _ _).1 types
  obtain rfl := laws.same_ty _ _ same
  obtain ⟨target, refers, viewed⟩ := Option.bind_eq_some_iff.1 viewed
  obtain ⟨tr, typed0, refers0⟩ := Option.bind_eq_some_iff.1 type0
  obtain ⟨_, p, ms, q, ss, keys, refers', content, _, _, _, _, captured, own, _⟩ := mapEntriesAt_parts taken.2.2
  obtain rfl := Option.some.inj (refers.symm.trans refers')
  simp only [captureTyped, Bool.and_eq_true] at captured
  obtain ⟨e0, element, _⟩ := (Option.any_eq_true _ _).1 captured.2
  obtain ⟨entry, eq, layout⟩ := laws.entries_viewed tc ty0 target _ e0 cells keyed elemMap viewed element
  exact ⟨tr, ty0, target, e0, p, ms, q, ss, keys, typed0, refers0, refers, entry, element, layout, content, own,
    captured.1.1.2, by simp [entryTy, cells, keyed, elemMap, eq]⟩

/-- The entries selected in the map that a settled reference holds are settled, in the
order of the set's keys. The map lies in the store also where there is no key. -/
theorem named_entries (laws : StateLaws σ) {S : State σ} (wS : S.WellFormed = true) {name len map set : String}
    {t : σ.Ty} {e : Term} (formed : (Act.entries name len map set t e : Act σ).formedIn S = true)
    {u w : SValuation} {a b : ArrivalAt σ} (cover : CoversUnder σ S a u) {A : Place → σ.Ty → Prop}
    (taken : ActTaken σ S u a b (.entries name len map set t e))
    (output : ActOutput S (.entries name len map set t e) u w)
    (coverT : CoversUnder σ (S.perform (.entries name len map set t e)) b w)
    (made : Tracked σ S u a.store A (S.canon map)) :
    Follows σ (S.perform (.entries name len map set t e)) w a.store (Reached σ a.store A)
      ((S.perform (.entries name len map set t e)).canon name) := by
  have wf := wellFormed_iff.1 wS
  have formed' := formed
  simp only [Act.formedIn, Bool.and_eq_true] at formed'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨fresh, _⟩, ne⟩, isMap⟩, isSet⟩, _⟩, _⟩, known⟩, _⟩, each⟩ := formed'
  obtain ⟨_, _, _, _, p, ms, q, ss, keys, typed0, refers0, refers, entry, element, layout, content, own, apart, _⟩ :=
    entries_parts laws formed taken
  have there := mapEntriesAt_there taken.2.2 content
  obtain ⟨tg, mem, one, settled⟩ := tracked_target wS isMap known made content typed0 refers0
  obtain ⟨ver, hr⟩ := Option.isSome_iff_exists.1 (Bool.and_eq_true_iff.1 (List.all_eq_true.1 each tg mem)).2
  have changed : ∀ x ∈ S.targetsOf S.nodes.length map, ∀ y,
      S.entriesTarget (S.canon map) (S.canon set) x = some y →
      y.selected u (evalAll σ u S) = x.selected u (evalAll σ u S) := by
    intro x _ y eq
    unfold State.entriesTarget at eq
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 eq
    rfl
  have part : S.entriesTarget (S.canon map) (S.canon set) tg = some { tg with
      ver, capture := .entries (S.canon map) (S.canon set), projection := S.projectionOf tg.root } := by
    unfold State.entriesTarget
    rw [hr]
    rfl
  have node : (S.perform (.entries name len map set t e)).node? name = some ⟨name, .val (.ref
      ((S.targetsOf S.nodes.length map).filterMap (S.entriesTarget (S.canon map) (S.canon set)))), t⟩ :=
    RootTypes.node_formed (fresh_name fresh) (bne_iff_ne.1 ne) _ _ _ _ _ _ _ _
  refine made_quiet laws wS formed rfl cover taken taken.2.1 output coverT (fresh_name fresh).new (node?_mem node).1
    (entriesTarget_ok wf isMap isSet)
    (tg := { tg with
      ver, capture := .entries (S.canon map) (S.canon set), projection := S.projectionOf tg.root })
    ?_ fun h ty given ref' => ?_
  · rw [filter_changed changed, one, List.filterMap_cons_some part]
    rfl
  · obtain rfl := given_run rfl own given
    obtain rfl := Option.some.inj (refers.symm.trans ref')
    exact entries_settled laws cover settled entry element layout keys apart there ver _ _

/-! ## A run of the elements of a root's path -/

theorem source_valid {st : State σ} {a : ArrivalAt σ} {root : String} {source : Held}
    (h : rootSource st a root = some source) : formalValid st a root = true := by
  unfold rootSource at h
  unfold formalValid
  cases formal : st.formal? root with
  | none => rfl
  | some d =>
    rw [formal] at h
    dsimp only at h
    obtain ⟨p, at_, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, valid, _⟩ := Option.bind_eq_some_iff.1 h
    show ((a.place d.parameter).any fun p => σ.refValid a.history p.root) = true
    rw [at_]
    exact of_guard_some valid

/-- The place a run is formed of is the one the root's path selects from what the root's
paths start from. -/
theorem base_selected {st : State σ} {v : SValuation} {a : ArrivalAt σ} {root ver : String} {p b : Place} {baseTy : σ.Ty}
    {parent source : Held} {path : SPath} (stand : Stand σ st v root p baseTy parent) (hr : st.rootVer root = some ver)
    (hty : st.tyOf ver = some baseTy) (at_ : a.place root = some p) (hs : rootSource st a root = some source)
    (whole : path = [] → st.projectionOf root = none) (leads : (st.formal? root).isSome = true → ∀ path,
      formalPlace σ st v a root path =
        selectedPlace σ a.store (contentIndex (evalAll σ v st)) baseTy parent (path.canonical st.canon))
    (hb : runBase σ st v a ver p source (path.canonical st.canon) = some b) :
    selectedPlace σ a.store (contentIndex (evalAll σ v st)) baseTy parent (path.canonical st.canon) = some b := by
  unfold runBase at hb
  by_cases e : path = []
  · subst e
    rcases stand.kind with ⟨_, ks, rfl⟩ | ⟨c, _, _, _, some_, _⟩
    · exact hb
    · rw [whole rfl] at some_
      cases some_
  · rw [ite_eq_right fun h => e (canonical_nil (List.isEmpty_iff.1 h)), hty, Option.bind_some] at hb
    unfold rootSource at hs
    cases formal : st.formal? root with
    | none =>
      rw [formal, at_] at hs
      obtain rfl : Held.ref p = source := Option.some.inj hs
      have proj : st.projectionOf root = none := by
        unfold State.projectionOf
        rw [formal]
        rfl
      rcases stand.kind with ⟨_, ks, rfl⟩ | ⟨c, _, _, _, some_, _⟩
      · exact (selected_ks _ _ _).trans hb
      · rw [proj] at some_
        cases some_
    | some d =>
      rw [formal] at hs
      dsimp only at hs
      obtain ⟨_, _, hs⟩ := Option.bind_eq_some_iff.1 hs
      obtain ⟨_, _, hs⟩ := Option.bind_eq_some_iff.1 hs
      rw [← leads (by rw [formal]; rfl) path]
      simp [formalPlace, formal, hr, hty, hs, hb]

theorem named_formRange (laws : StateLaws σ) {S : State σ} (wS : S.WellFormed = true) {name len root : String}
    {path : SPath} {t : σ.Ty} {sel : Capture} {e : Term}
    (formed : (Act.formRange name len root path t sel e : Act σ).formedIn S = true)
    {u w : SValuation} {a b : ArrivalAt σ} (cover : CoversUnder σ S a u) {A : Place → σ.Ty → Prop} {tr : String → Prop} (al : AliveWith σ S u a A tr)
    (taken : ActTaken σ S u a b (.formRange name len root path t sel e))
    (output : ActOutput S (.formRange name len root path t sel e) u w)
    (coverT : CoversUnder σ (S.perform (.formRange name len root path t sel e)) b w)
    (made : ∀ mode lo hi ref, sel = .interval mode lo hi (some ref) → Tracked σ S u a.store A (S.canon ref)) :
    Follows σ (S.perform (.formRange name len root path t sel e)) w a.store (Reached σ a.store A)
      ((S.perform (.formRange name len root path t sel e)).canon name) := by
  have wf := wellFormed_iff.1 wS
  have formed' := formed
  simp only [Act.formedIn, Bool.and_eq_true] at formed'
  obtain ⟨⟨⟨⟨⟨⟨fresh, _⟩, ne⟩, rangeOk⟩, ops⟩, _⟩, kept, selOk⟩ := formed'
  have sub : path.subscripts.all S.readsVal = true := by
    unfold State.referenceRange at rangeOk
    rw [Bool.and_eq_true] at rangeOk
    exact rangeOk.1
  obtain ⟨_, _, ranged, slots, counted⟩ := id taken
  obtain ⟨tc, ver, bt, p, source, b0, g, cells, hr, hbt, at_, hs, hb, selection, own, target, el, refers, _, captured⟩ :=
    rangeAt_parts ranged
  obtain ⟨baseTy, hty, typed⟩ := Option.bind_eq_some_iff.1 hbt
  have isRun : (sel.canonical S.canon).isRun = true := by
    cases sel <;> first
      | (cases selOk; done)
      | rfl
  obtain ⟨b1, es, ks, rfl⟩ : ∃ b1 es ks, g = .range b1 es ks := by
    cases g with
    | owned _ => cases captured
    | range b1 es ks => exact ⟨b1, es, ks, rfl⟩
    | ref q ks =>
      simp only [captureTyped, Bool.and_eq_true] at captured
      unfold Capture.isRun at isRun
      rw [Option.isNone_iff_eq_none.1 captured.1.1] at isRun
      cases isRun
  simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at captured
  obtain ⟨⟨⟨⟨_, base⟩, apart⟩, _⟩, _⟩ := captured
  subst base
  have node : (S.perform (.formRange name len root path t sel e)).node? name = some ⟨name, .val (.ref
      [⟨[], root, ver, path.canonical S.canon, sel.canonical S.canon, S.projectionOf root, none, false, false⟩]), t⟩ := by
    show (S.formRange name len root path t sel (S.canonTerm e)).node? name = _
    unfold State.formRange
    rw [hr]
    exact RootTypes.node_formed (fresh_name fresh) (bne_iff_ne.1 ne) _ _ _ _ _ _ _ _
  refine made_quiet laws wS formed rfl cover taken taken.2.1 output coverT
    (fresh_name fresh).new (node?_mem node).1 (fun x hx => ?_)
    (tg := ⟨[], root, ver, path.canonical S.canon, sel.canonical S.canon, S.projectionOf root, none, false, false⟩) rfl
    fun h ty given ref' => ?_
  · rw [List.mem_singleton.1 hx]
    exact rootTarget_ok wf hr sub ops
  obtain rfl := given_run isRun own given
  obtain rfl := Option.some.inj (refers.symm.trans ref')
  by_cases part : ∃ mode lo hi ref, sel = .interval mode lo hi (some ref)
  · -- Some of the elements of a run.
    obtain ⟨mode, lo, hi, ref, rfl⟩ := part
    dsimp only at selOk
    simp only [Bool.and_eq_true] at selOk
    obtain ⟨⟨⟨_, known⟩, same⟩, each⟩ := selOk
    have typed0 := sameTy_some laws same
    obtain ⟨b2, es2, ks2, eq, _, es', ks', l, h1, content, baseEq, _, _, _, _, _, some_⟩ :=
      selectionAt_run (memo := evalAll σ u S) laws cells (fun none_ => by cases none_) selection
    obtain ⟨rfl, rfl, rfl⟩ := Held.range.inj eq
    have isRef : S.readsVal ref = true := by
      refine List.all_eq_true.1 ops ref ?_
      exact List.mem_append_right _ List.mem_cons_self
    obtain ⟨tg, mem, _, settled⟩ := tracked_target wS isRef known (made mode lo hi ref rfl) content typed0 refers
    have one := List.all_eq_true.1 each tg mem
    simp only [Bool.and_eq_true, beq_iff_eq] at one
    obtain ⟨⟨⟨⟨sameRoot, samePath⟩, _⟩, _⟩, _⟩ := one
    exact shorter_settled ks baseEq settled (by rw [some_]; exact (List.take_sublist _ _).trans (List.drop_sublist _ _)) apart
      sameRoot.symm samePath.symm rfl (by rw [sameRoot]) rfl
  · have noParent : (sel.canonical S.canon).parent? = none := by
      cases sel with
      | interval mode lo hi par =>
        cases par with
        | none => rfl
        | some ref => exact absurd ⟨mode, lo, hi, ref, rfl⟩ part
      | element _ _ | entries _ _ => cases selOk
      | _ => rfl
    have whole : path = [] → S.projectionOf root = none := by
      intro empty
      have cond : ((S.formal? root).isNone || S.formalsRooted && ((S.projectionOf root).isNone || !path.isEmpty)) = true := by
        cases sel with
        | interval mode lo hi par =>
          cases par with
          | none => exact selOk
          | some ref => exact absurd ⟨mode, lo, hi, ref, rfl⟩ part
        | page _ => exact selOk
        | segment _ => exact selOk
        | all => exact selOk
        | _ => cases selOk
      subst empty
      rw [Bool.or_eq_true, Bool.and_eq_true] at cond
      rcases cond with none_ | ⟨_, none_⟩
      · unfold State.projectionOf
        rw [Option.isNone_iff_eq_none.1 none_]
        rfl
      · simpa using none_
    obtain ⟨p', parent, stand, at', spots, leads⟩ := root_spots wS cover al hr hty (source_valid hs) kept
    obtain rfl := Option.some.inj (at'.symm.trans at_)
    have chosen := base_selected stand hr hty at_ hs whole leads hb
    have settled := root_settled laws (tg := ⟨[], root, ver, path.canonical S.canon, .plain, S.projectionOf root, none, false, false⟩) ks
      stand hr (root_isVer wf hr) hty spots rfl rfl typed chosen counted rfl
    obtain ⟨⟨ty1, el1, b2, es2, ks2, eq1, elem0, elem, own', below⟩, _⟩ := slots fun r _ _ _ some_ => by
      rw [noParent] at some_
      cases some_
    obtain ⟨rfl, rfl, rfl⟩ := Held.range.inj (Option.some.inj (own.symm.trans own'))
    obtain ⟨ver', baseTy', hr', hty', typed'⟩ := versionType_spec eq1
    obtain rfl := Option.some.inj (hr.symm.trans hr')
    obtain rfl := Option.some.inj (hty.symm.trans hty')
    rw [pathTy_canonical] at typed
    obtain rfl := Option.some.inj (typed.symm.trans typed')
    rw [Option.bind_some, refers, Option.bind_some] at elem
    refine settled_once (run_settled laws cover ks settled elem0 elem below apart (selection_there noParent selection) rfl rfl isRun
      ?_ (.inr ⟨rfl, ?_⟩) rfl rfl)
    · intro par way eq
      cases sel <;> cases eq
      cases selOk
    · intro q
      have self : (q == q) = true := beq_self_eq_true q
      cases sel with
      | interval mode lo hi par =>
        cases par with
        | none => exact self
        | some ref => exact absurd ⟨mode, lo, hi, ref, rfl⟩ part
      | page _ => exact self
      | segment _ => exact self
      | all => exact self
      | _ => cases selOk

end HeldReferences
end DescribeProof
end Kernel
