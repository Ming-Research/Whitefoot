module

public import Whitefoot.StateProof.Selections

/-!
# A clause's read of a typed value (part L8)

`ReadUse.available` asks that each part a read selects in the value a reference
names have its type, under the clause's binders. It follows from the type of
that value, or, for a range, of its elements: a step of a read goes to a part
of its declared type, or to none, and then the read says nothing
(`observe_typed`). So what `ClauseReadsAvailable` needs of each clause is only
the entry of the root, that its reference is valid, and what it selects
(`available_place`, `available_range`).
-/

@[expose] public section


namespace Kernel
namespace StateProof

variable {σ : StateSetting}

/-- The steps a clause's read makes: no step of an effect row's region. -/
def readStep : ObservationStep → Bool
  | .every | .group _ => false
  | _ => true

/-- The path of a term has only the steps of a read. -/
theorem observation_reads (pos : Term → ObservationStep) (hp : ∀ t, readStep (pos t) = true) :
    ∀ t : Term, (t.observation pos).all readStep = true
  | .field t _ => by simp [Term.observation, observation_reads pos hp t, readStep]
  | .payload t _ _ => by simp [Term.observation, observation_reads pos hp t, readStep]
  | .index t i => by simp [Term.observation, observation_reads pos hp t, hp i]
  | .measure t _ => by simp [Term.observation, observation_reads pos hp t, readStep]
  | .deref _ => rfl
  | .lit .. => rfl
  | .flt .. => rfl
  | .name _ => rfl
  | .entry _ => rfl
  | .row .. => rfl
  | .add .. => rfl
  | .sub .. => rfl
  | .mul .. => rfl

theorem typedHeld_of_typed (laws : StateLaws σ) {w : Owned} {ty : σ.Ty} (h : σ.typed w ty = true) :
    typedHeld σ (.owned w) ty = true := by
  simp only [typedHeld, inTypeRange_of_typed laws h, h, Bool.and_self]

theorem typed_of_typedHeld {w : Owned} {ty : σ.Ty} (h : typedHeld σ (.owned w) ty = true) :
    σ.typed w ty = true := by
  simp only [typedHeld, Bool.and_eq_true] at h
  exact h.2

private theorem field_part (laws : StateLaws σ) {a x : Owned} {ty el : σ.Ty} {f : String} {i : Nat}
    (ha : σ.typed a ty = true) (hf : σ.field ty f = some (i, el)) (hx : a.at? [i] = some x) :
    σ.typed x el = true :=
  laws.parts (fun _ => none) a ty [.field f] [i] el x ha (by simp [walkPath, hf, hx]) hx

private theorem payload_part (laws : StateLaws σ) {a x : Owned} {ty el : σ.Ty} {v f : String} {vs : List String}
    {i : Nat} (ha : σ.typed a ty = true) (hv : σ.variants ty = some vs)
    (hf : σ.payloadField ty v f = some (i, el)) (tag : (a.tag?.isSome && indexIn v vs == a.tag?) = true)
    (hx : a.at? [i] = some x) : σ.typed x el = true :=
  laws.parts (fun _ => none) a ty [.payload v f] [i] el x ha
    (by simp only [walkPath, hv, hf, tag, hx, ite_true, Option.map_some]) hx

private theorem index_part (laws : StateLaws σ) {a x : Owned} {ty el : σ.Ty} {z : Int} {k : Nat}
    (ha : σ.typed a ty = true) (he : σ.element ty = some el) (hs : σ.slot ty a z = some k)
    (hx : a.at? (σ.toRelSetting.slotPath ty k) = some x) : σ.typed x el = true :=
  laws.parts (fun _ => some z) a ty [.index "i"] (σ.toRelSetting.slotPath ty k) el x ha
    (by simp only [walkPath, he, hs, hx, Option.map_some, List.append_nil]) hx

/-- A type with elements has no field (`StateLaws.layout_apart`). -/
private theorem no_field (laws : StateLaws σ) (a : Owned) {ty el e : σ.Ty} {f : String} {i : Nat}
    (he : σ.element ty = some el) (hf : σ.field ty f = some (i, e)) : False := by
  have h := laws.layout_apart a ty (.field f) (.field f) (.slot 0)
  simp [layoutApart, ObservationStep.part, hf, he] at h

private theorem no_payload (laws : StateLaws σ) (a : Owned) {ty el e : σ.Ty} {v f : String} {vs : List String}
    {i : Nat} (he : σ.element ty = some el) (hv : σ.variants ty = some vs)
    (hf : σ.payloadField ty v f = some (i, e)) (tag : (a.tag?.isSome && indexIn v vs == a.tag?) = true) :
    False := by
  have h := laws.layout_apart a ty (.payload v f) (.payload v f) (.slot 0)
  simp only [layoutApart, ObservationStep.part, hv, hf, tag, ite_true, he] at h
  simp at h

private theorem base_part {ty : σ.Ty} {w : Option Owned} {q : Path}
    (h : ∀ a x, w = some a → a.at? q = some x → σ.typed x ty = true) :
    ReadBase σ ty (w.bind fun a => a.at? q) false := by
  intro x hx
  obtain ⟨a, ha, hx⟩ := Option.bind_eq_some_iff.mp hx
  exact h a x ha hx

private theorem all_support {l : List Path} (f : Path → ObservedPart) (h : ∀ p, (f p).support = true) :
    (l.map f).all (fun p => p.support || p.typed) = true := by
  simp [List.all_map, List.all_eq_true, h]

/-- Every part a read selects in a typed value has its type, or records how a
selection went. -/
theorem observe_typed (laws : StateLaws σ) (idx : String → Option Int) :
    ∀ (path : ObservationPath) (pre : Path) (ty : σ.Ty) (w : Option Owned) (projected : Bool),
      path.all readStep = true → ReadBase σ ty w projected →
      (observePath σ idx path pre ty w projected).all (fun p => p.support || p.typed) = true := by
  intro path
  induction path with
  | nil =>
    intro pre ty w projected _ base
    cases projected with
    | false =>
      cases w with
      | none => simp [observePath]
      | some a => simp [observePath, typedHeld_of_typed laws (base a rfl)]
    | true =>
      obtain ⟨el, a, he, rfl, parts⟩ := base
      simp only [observePath, he, ite_true, List.all_map, List.all_eq_true]
      intro i _
      cases hx : a.at? [i] with
      | none => simp [hx]
      | some x => simp [hx, typedHeld_of_typed laws (parts i x hx)]
  | cons step rest ih =>
    intro pre ty w projected steps base
    obtain ⟨here, steps⟩ := Bool.and_eq_true_iff.mp (show (readStep step && rest.all readStep) = true from steps)
    cases step with
    | every => cases here
    | group _ => cases here
    | missing => simp [observePath]
    | field f =>
      simp only [observePath]
      cases hf : σ.field ty f with
      | none => simp
      | some e =>
        obtain ⟨i, el⟩ := e
        cases w with
        | none => simp
        | some a =>
          refine ih _ _ _ _ steps ?_
          cases projected with
          | true =>
            obtain ⟨el', _, he, _⟩ := base
            exact (no_field laws a he hf).elim
          | false =>
            refine base_part fun b x hb hx => ?_
            cases hb
            exact field_part laws (base a rfl) hf hx
    | payload v f =>
      simp only [observePath]
      cases hv : σ.variants ty with
      | none => simp
      | some vs =>
        cases hf : σ.payloadField ty v f with
        | none => simp
        | some e =>
          obtain ⟨i, el⟩ := e
          dsimp only
          split
          · next tag =>
            cases w with
            | none => simp at tag
            | some a =>
              rw [List.all_cons, Bool.true_or, Bool.true_and]
              refine ih _ _ _ _ steps ?_
              cases projected with
              | true =>
                obtain ⟨el', _, he, _⟩ := base
                exact (no_payload laws a he hv hf tag).elim
              | false =>
                refine base_part fun b x hb hx => ?_
                cases hb
                exact payload_part laws (base a rfl) hv hf tag hx
          · simp
    | measure m =>
      simp only [observePath]
      cases projected with
      | true => simp
      | false =>
        cases w with
        | none => simp
        | some a =>
          simp only [Bool.false_eq_true, ite_false, List.all_append, Bool.and_eq_true]
          exact ⟨all_support _ fun _ => rfl, by simp⟩
    | index z =>
      simp only [observePath]
      cases w with
      | none => simp
      | some a =>
        cases he : σ.element ty with
        | none => simp
        | some el =>
          cases projected with
          | true =>
            obtain ⟨el', a', he', ha, parts⟩ := base
            cases ha
            cases he.symm.trans he'
            simp only [ite_true, List.nil_append]
            split
            · next hs =>
              rw [List.all_cons, Bool.true_or, Bool.true_and]
              refine ih _ _ _ _ steps (base_part fun b x hb hx => ?_)
              cases hb
              exact parts _ x hx
            · simp
          | false =>
            simp only [Bool.false_eq_true, ite_false, List.all_append, Bool.and_eq_true]
            refine ⟨all_support _ fun _ => rfl, ?_⟩
            cases hs : σ.slot ty a z with
            | none => simp
            | some k =>
              dsimp only
              rw [List.all_cons, Bool.true_or, Bool.true_and]
              refine ih _ _ _ _ steps (base_part fun b x hb hx => ?_)
              cases hb
              exact index_part laws (base a rfl) he hs hx

/-- What holds in every frame holds under any binders. -/
theorem underBinders_of_all {τ : RelSetting} {P : RelFrame τ → Prop} (h : ∀ f, P f) :
    ∀ (bs : List Binder) (f : RelFrame τ), underBinders τ P f bs
  | [], f => h f
  | b :: bs, f => by
    intro lo hi _ _ z _ _
    exact underBinders_of_all h bs (f.bind b.var z)

private theorem observed_under (laws : StateLaws σ) {u : ReadUse} {f : RelFrame σ.toRelSetting} {ty : σ.Ty}
    {w : Owned} {projected : Bool} (base : ReadBase σ ty (some w) projected) :
    underBinders σ.toRelSetting (fun env =>
      (observePath σ (fun _ => none) (u.term.observation fun t =>
        ((evalInt σ.toRelSetting env t).map ObservationStep.index).getD .missing) [] ty (some w) projected).all
          (fun p => p.support || p.typed) = true) f u.scope :=
  underBinders_of_all (fun env => observe_typed laws _ _ _ _ _ _
    (observation_reads _ (fun t => by cases evalInt σ.toRelSetting env t <;> rfl) _) base) _ _

/-- A read through a valid reference to one place that holds a typed value. -/
theorem available_place (laws : StateLaws σ) {f : RelFrame σ.toRelSetting} {u : ReadUse} {atEntry : Bool}
    (sel : u.selection = some atEntry) {e : RootEntry σ.toRelSetting} {ty : σ.Ty} {w : Owned} {p : Place}
    {ks : List Place} (root : f.lookup u.root = some e) (valid : σ.refValid f.history e.root = true)
    (referent : σ.referent e.ty = some ty) (held : e.held = .ref p ks)
    (content : ownedAt (if atEntry then f.entry else f.now) p = some w) (typed : σ.typed w ty = true) :
    u.available σ f := by
  unfold ReadUse.available
  rw [sel]
  refine ⟨e, ty, w, root, valid, referent, ?_, ?_, ?_⟩
  · rw [held]
    exact content
  · rw [held]
    exact typedHeld_of_typed laws typed
  · rw [held]
    exact observed_under laws fun a ha => by cases ha; exact typed

/-- A read through a valid reference to a range whose elements hold typed
values, and are no more than its length's type counts. -/
theorem available_range (laws : StateLaws σ) {f : RelFrame σ.toRelSetting} {u : ReadUse} {atEntry : Bool}
    (sel : u.selection = some atEntry) {e : RootEntry σ.toRelSetting} {ty : σ.Ty} {b : RunBase}
    {es ks : List Place} (root : f.lookup u.root = some e) (valid : σ.refValid f.history e.root = true)
    (referent : σ.referent e.ty = some ty) (held : e.held = .range b es ks) (distinct : es.Nodup)
    (covered : ∀ p ∈ es, b.covers p = true)
    (elements : ElementsHeld σ (if atEntry then f.entry else f.now) ty es)
    (counted : inTypeRange σ (.owned (.int 64 false (Int.ofNat es.length))) (σ.int 64 false) = true) :
    u.available σ f := by
  unfold ReadUse.available
  rw [sel]
  refine ⟨e, ty, projectRange (if atEntry then f.entry else f.now) es, root, valid, referent, ?_, ?_, ?_⟩
  · rw [held]
    rfl
  · rw [held]
    exact ⟨distinct, covered, elements, counted⟩
  · rw [held]
    obtain ⟨el, element, each⟩ := elements
    refine observed_under laws ⟨el, _, element, rfl, fun i x hx => ?_⟩
    rw [projectRange_get] at hx
    obtain ⟨p, hp, hx⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨w, hw, typed⟩ := each p (List.mem_of_getElem? hp)
    cases hw.symm.trans hx
    exact typed_of_typedHeld typed

/-- A selection a valid reference makes is available at any other scope and
term, and under any history that has the reference valid. -/
theorem available_elsewhere (laws : StateLaws σ) {f : RelFrame σ.toRelSetting} {u : ReadUse}
    (available : u.available σ f) (scope : List Binder) (term : Term) {h : σ.History}
    (keep : ∀ e, f.lookup u.root = some e → σ.refValid f.history e.root = true → σ.refValid h e.root = true) :
    ReadUse.available σ { f with history := h } { u with scope, term } := by
  unfold ReadUse.available at available
  cases sel : u.selection with
  | none =>
    rw [sel] at available
    unfold ReadUse.available
    simp only [sel]
    refine ⟨?_, available.2⟩
    have read := available.1
    unfold readHolds at read ⊢
    have same : readAt σ.toRelSetting { f with history := h } false (.name u.root) =
        readAt σ.toRelSetting f false (.name u.root) := by
      simp only [readAt]
      rfl
    have value : evalVal σ.toRelSetting { f with history := h } (.name u.root) =
        evalVal σ.toRelSetting f (.name u.root) := by
      simp only [evalVal]
      rfl
    rw [same, value]
    exact read
  | some early =>
    rw [sel] at available
    obtain ⟨e, ty, w, root, live, ref, content, shape, _⟩ := available
    have chosen : ({ u with scope, term } : ReadUse).selection = some early := sel
    cases held : e.held with
    | owned =>
      rw [held] at content
      cases content
    | ref p ks =>
      rw [held] at content shape
      exact available_place (f := { f with history := h }) laws chosen root (keep e root live) ref held content (typed_of_typedHeld shape)
    | range b es ks =>
      rw [held] at shape
      exact available_range (f := { f with history := h }) laws chosen root (keep e root live) ref held shape.1 shape.2.1 shape.2.2.1 shape.2.2.2

/-- Substituting a retained length can make a formerly undefined
endpoint or index evaluable. Re-establish the observations for the
new tuples from the typed storage, without assuming that they occurred
under the original binders. The root and version are unchanged. -/
theorem available_reindexed (laws : StateLaws σ) {f : RelFrame σ.toRelSetting} {u : ReadUse}
    (available : u.available σ f) (scope : List Binder) (term : Term) :
    ReadUse.available σ f { u with scope, term } :=
  available_elsewhere laws available scope term fun _ _ live => live

/-- What a valid reference selects does not depend on which history has it
valid. -/
theorem available_revalidated (laws : StateLaws σ) {f : RelFrame σ.toRelSetting} {u : ReadUse}
    (available : u.available σ f) {h : σ.History}
    (keep : ∀ e, f.lookup u.root = some e → σ.refValid f.history e.root = true → σ.refValid h e.root = true) :
    u.available σ { f with history := h } :=
  available_elsewhere laws available u.scope u.term keep

end StateProof
end Kernel
